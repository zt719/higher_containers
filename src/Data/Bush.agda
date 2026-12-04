{-# OPTIONS --cubical #-}

-- The container representation of Bush (Section "Semantics of Nested
-- Datatypes" of the paper): Bushᶜ = S ◃ P, defined by
-- induction-induction, is the initial algebra of the endofunctor
--
--   SigBushᶜ SP = ⊤ᶜ ⊎ᶜ Idᶜ ×ᶜ SP ◯ᶜ SP
--
-- on containers.

module Data.Bush where

open import Prelude
open import Data.Cont.Base
open import Data.Cont.Morphism
open import Data.Cont.Categorical

private
  variable
    SP TQ : Cont

  infixr 0 _$_
  _$_ : {A : Type} {B : Type₁} → (A → B) → A → B
  f $ a = f a

------------------------------------------------------------------------
-- The signature

SigBushᶜ : Cont → Cont
SigBushᶜ SP = ⊤ᶜ ⊎ᶜ Idᶜ ×ᶜ SP ◯ᶜ SP

SigBushᶜ₁ : SP →ᶜ TQ → SigBushᶜ SP →ᶜ SigBushᶜ TQ
SigBushᶜ₁ f = idᶜ ⊎ᶜ₁ (idᶜ ×ᶜ₁ (f ◯ᶜ₁ f))

------------------------------------------------------------------------
-- Shapes and positions

mutual
  record S : Type where
    inductive
    pattern
    constructor mkS
    field
      desS : ⊤ ⊎ Σ[ s ∈ S ] (P s → S)

  record P (s : S) : Type where
    inductive
    pattern
    constructor mkP
    field
      desP : (λ { (inj₁ tt) → ⊥ ; (inj₂ (s , f)) → ⊤ ⊎ Σ[ p ∈ P s ] P (f p) }) $ (S.desS s)

Bushᶜ : Cont
Bushᶜ = S ◃ P

------------------------------------------------------------------------
-- The algebra and its inverse

module _ where
  open Cont (SigBushᶜ Bushᶜ) renaming (S to S′ ; P to P′)

  supS : S′ → S
  supS (inj₁ tt) = mkS (inj₁ tt)
  supS (inj₂ (tt , sf)) = mkS (inj₂ sf)

  supP : (x : S′) → P (supS x) → P′ x
  supP (inj₁ tt) (mkP ())
  supP (inj₂ (tt , sf)) (mkP p) = p

  supBush : SigBushᶜ Bushᶜ →ᶜ Bushᶜ
  supBush = supS ◃ supP

  supS⁻ : S → S′
  supS⁻ (mkS (inj₁ tt)) = inj₁ tt
  supS⁻ (mkS (inj₂ sf)) = inj₂ (tt , sf)

  supP⁻ : (s : S) → P′ (supS⁻ s) → P s
  supP⁻ (mkS (inj₂ sf)) p = mkP p

  supBush⁻ : Bushᶜ →ᶜ SigBushᶜ Bushᶜ
  supBush⁻ = supS⁻ ◃ supP⁻

  sup∘sup⁻S : (s : S) → supS (supS⁻ s) ≡ s
  sup∘sup⁻S (mkS (inj₁ tt)) = refl
  sup∘sup⁻S (mkS (inj₂ sf)) = refl

  sup∘sup⁻P : (s : S)
    → PathP (λ i → P (sup∘sup⁻S s i) → P s) (λ q → supP⁻ s (supP (supS⁻ s) q)) (λ q → q)
  sup∘sup⁻P (mkS (inj₁ tt)) i (mkP ())
  sup∘sup⁻P (mkS (inj₂ sf)) i (mkP p) = mkP p

  sup∘sup⁻ : supBush ∘ᶜ supBush⁻ ≡ idᶜ
  sup∘sup⁻ i = (λ s → sup∘sup⁻S s i) ◃ (λ s → sup∘sup⁻P s i)

------------------------------------------------------------------------
-- Folding

module _ {TQ : Cont} (α : SigBushᶜ TQ →ᶜ TQ) where

  open Cont TQ renaming (S to T ; P to Q)
  open Cont (SigBushᶜ TQ) renaming (S to T′ ; P to Q′)
  open _→ᶜ_ α renaming (fS to αS ; fP to αP)

  mutual
    foldS : S → T
    foldS (mkS d) = αS (auxS d)

    auxS : ⊤ ⊎ Σ[ s ∈ S ] (P s → S) → T′
    auxS (inj₁ tt) = inj₁ tt
    auxS (inj₂ (s , f)) = inj₂ (tt , foldS s , λ q → foldS (f (foldP s q)))

    foldP : (s : S) → Q (foldS s) → P s
    foldP (mkS (inj₁ tt)) q = mkP (αP (inj₁ tt) q)
    foldP (mkS (inj₂ (s , f))) q = mkP (auxP s f (αP (auxS (inj₂ (s , f))) q))

    auxP : (s : S) (f : P s → S)
         → ⊤ ⊎ Σ[ q ∈ Q (foldS s) ] Q (foldS (f (foldP s q)))
         → ⊤ ⊎ Σ[ p ∈ P s ] P (f p)
    auxP s f (inj₁ tt) = inj₁ tt
    auxP s f (inj₂ (q , q′)) = inj₂ (foldP s q , foldP (f (foldP s q)) q′)

  foldBush : Bushᶜ →ᶜ TQ
  foldBush = foldS ◃ foldP

  -- The fold is an algebra morphism

  private
    G = SigBushᶜ₁ {SP = Bushᶜ} foldBush
    open _→ᶜ_ G renaming (fS to GS ; fP to GP)

  commS : (x : Cont.S (SigBushᶜ Bushᶜ)) → foldS (supS x) ≡ αS (GS x)
  commS (inj₁ tt) = refl
  commS (inj₂ (tt , sf)) = refl

  commP : (x : Cont.S (SigBushᶜ Bushᶜ))
    → PathP (λ i → Q (commS x i) → Cont.P (SigBushᶜ Bushᶜ) x)
            (λ q → supP x (foldP (supS x) q)) (λ q → GP x (αP (GS x) q))
  commP (inj₁ tt) i q = ⊥-elim {A = supP (inj₁ tt) (foldP (supS (inj₁ tt)) q)
                                   ≡ GP (inj₁ tt) (αP (GS (inj₁ tt)) q)}
                               (αP (inj₁ tt) q) i
  commP (inj₂ (tt , (s , f))) i q = lem (αP (GS (inj₂ (tt , (s , f)))) q) i
    where
    lem : (p : _) → auxP s f p ≡ GP (inj₂ (tt , (s , f))) p
    lem (inj₁ tt) = refl
    lem (inj₂ (q , q′)) = refl

  foldBush-comm : foldBush ∘ᶜ supBush ≡ α ∘ᶜ SigBushᶜ₁ foldBush
  foldBush-comm i = (λ x → commS x i) ◃ (λ x → commP x i)

------------------------------------------------------------------------
-- Folding is unique

module _ {TQ : Cont} (α : SigBushᶜ TQ →ᶜ TQ)
         (h : Bushᶜ →ᶜ TQ) (h-comm : h ∘ᶜ supBush ≡ α ∘ᶜ SigBushᶜ₁ h) where

  open Cont TQ renaming (S to T ; P to Q)
  open _→ᶜ_ α renaming (fS to αS ; fP to αP)
  open _→ᶜ_ h renaming (fS to hS ; fP to hP)
  open _→ᶜ_ (SigBushᶜ₁ {SP = Bushᶜ} h) renaming (fS to GS ; fP to GP)

  h-unfold : h ≡ α ∘ᶜ SigBushᶜ₁ h ∘ᶜ supBush⁻
  h-unfold = cong (h ∘ᶜ_) (sym sup∘sup⁻) ∙ cong (_∘ᶜ supBush⁻) h-comm

  -- the position part of the fold, after α
  kP : (s : S) → Cont.P (SigBushᶜ TQ) (auxS α (S.desS s)) → P s
  kP (mkS (inj₁ tt)) p = mkP p
  kP (mkS (inj₂ (s , f))) p = mkP (auxP α s f p)

  uniqS : (s : S) → hS s ≡ foldS α s

  uniqP : (s : S) → PathP (λ i → Q (uniqS s i) → P s) (hP s) (foldP α s)

  G∘sup⁻S : (s : S) → GS (supS⁻ s) ≡ auxS α (S.desS s)

  uniqP′ : (s : S)
    → PathP (λ i → Q (uniqS s i) → P s) (hP s) (λ q → kP s (αP (auxS α (S.desS s)) q))

  G∘sup⁻P : (s : S)
    → PathP (λ i → Cont.P (SigBushᶜ TQ) (G∘sup⁻S s i) → P s)
            (λ p → supP⁻ s (GP (supS⁻ s) p)) (kP s)

  uniqS s = (λ i → _→ᶜ_.fS (h-unfold i) s) ∙ cong αS (G∘sup⁻S s)

  uniqP′ s =
    compPathP' {B = λ t → Q t → P s}
               {p = λ i → _→ᶜ_.fS (h-unfold i) s}
               {q = cong αS (G∘sup⁻S s)}
      (λ i → _→ᶜ_.fP (h-unfold i) s)
      (λ i q → G∘sup⁻P s i (αP (G∘sup⁻S s i) q))

  -- kP after α is foldP, once s is a constructor
  uniqP (mkS (inj₁ tt)) = uniqP′ (mkS (inj₁ tt))
  uniqP (mkS (inj₂ sf)) = uniqP′ (mkS (inj₂ sf))

  G∘sup⁻S (mkS (inj₁ tt)) = refl
  G∘sup⁻S (mkS (inj₂ (s , f))) i =
    inj₂ (tt , uniqS s i , λ q → uniqS (f (uniqP s i q)) i)

  G∘sup⁻P (mkS (inj₁ tt)) i ()
  G∘sup⁻P (mkS (inj₂ (s , f))) i (inj₁ tt) = mkP (inj₁ tt)
  G∘sup⁻P (mkS (inj₂ (s , f))) i (inj₂ (q , q′)) =
    mkP (inj₂ (uniqP s i q , uniqP (f (uniqP s i q)) i q′))

  foldBush-uniq : h ≡ foldBush α
  foldBush-uniq i = (λ s → uniqS s i) ◃ (λ s → uniqP s i)
