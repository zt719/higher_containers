{-# OPTIONS --cubical #-}

-- Containers of kind (∗→∗)→(∗→∗) (Section 5 of the note), as functors
-- on 𝔻 = (Set → Set) × Set after uncurrying.
--
--   Γ : Mon   with  Γ.PX : Set       positions of X
--                   Γ.P  : Set       occurrences of F
--                   Γ.R  : Γ.P → Cont
--   H : Cont  with  H.S : Set,  H.M : H.S → Mon
--
--   Γ (F , X) = (Γ.PX → X) × (p : Γ.P) → F (Γ.R p (F , X))
--   H (F , X) = Σ (s : H.S). H.M s (F , X)
--
-- The two kinds of occurrences are combined into one product over
-- Γ.PX ⊎ Γ.P.

module Cont2FX where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal

open import Ends
open import Categories using (Fun ; FUN ; FUN-terminal)
open import Cont2 using (ΠF)

open Category hiding (_∘_)
open Functor
open Iso

------------------------------------------------------------------------
-- The category  𝔻 = (Set → Set) × Set
--
-- Morphisms are a record type rather than a Σ-type, so that the type
-- of a morphism determines its source and target (including the proofs
-- that the X-components are sets).

Ob : Type₁
Ob = Fun × hSet ℓ-zero

record DHom (x y : Ob) : Type₁ where
  constructor _,,_
  field
    nt : FUN [ fst x , fst y ]
    fn : ⟨ snd x ⟩ → ⟨ snd y ⟩

open DHom public

DHomΣ : {x y : Ob} → Iso (DHom x y) (FUN [ fst x , fst y ] × (⟨ snd x ⟩ → ⟨ snd y ⟩))
fun DHomΣ (α ,, f) = α , f
inv DHomΣ (α , f) = α ,, f
rightInv DHomΣ _ = refl
leftInv DHomΣ _ = refl

𝔻 : Category (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
ob 𝔻 = Ob
Hom[_,_] 𝔻 = DHom
id 𝔻 = FUN .id ,, (λ x → x)
_⋆_ 𝔻 f g = (nt f ⋆⟨ FUN ⟩ nt g) ,, (λ x → fn g (fn f x))
⋆IdL 𝔻 f = cong₂ _,,_ (FUN .⋆IdL (nt f)) refl
⋆IdR 𝔻 f = cong₂ _,,_ (FUN .⋆IdR (nt f)) refl
⋆Assoc 𝔻 f g h = cong₂ _,,_ (FUN .⋆Assoc (nt f) (nt g) (nt h)) refl
isSetHom 𝔻 {x} {y} = isOfHLevelRetractFromIso 2 DHomΣ
  (isSet× (FUN .isSetHom) (isSet→ (str (snd y))))

𝔻-terminal : Terminal 𝔻
fst 𝔻-terminal = fst FUN-terminal , (Unit , isSetUnit)
snd 𝔻-terminal (F , X) =
  (fst (snd FUN-terminal F) ,, λ _ → tt)
  , λ (α ,, f) → cong₂ _,,_ (snd (snd FUN-terminal F) α) refl

-- the X-component
SndF : Functor 𝔻 (SET ℓ-zero)
F-ob SndF (F , X) = X
F-hom SndF f = fn f
F-id SndF = refl
F-seq SndF f g = refl

-- (F , X) ↦ F (K (F , X))
appFX : Functor 𝔻 (SET ℓ-zero) → Functor 𝔻 (SET ℓ-zero)
F-ob (appFX K) (F , X) = F .F-ob (K .F-ob (F , X))
F-hom (appFX K) {F , X} {F' , X'} (α ,, f) v = at α (K .F-ob (F' , X')) (F .F-hom (K .F-hom (α ,, f)) v)
F-id (appFX K) {F , X} = funExt λ v →
    cong (λ (h : ⟨ K .F-ob (F , X) ⟩ → ⟨ K .F-ob (F , X) ⟩) →
            F .F-hom {K .F-ob (F , X)} {K .F-ob (F , X)} h v) (K .F-id {F , X})
  ∙ funExt⁻ (F .F-id) v
F-seq (appFX K) {F , X} {F' , X'} {F'' , X''} (α ,, f) (β ,, g) = funExt λ v →
  cong (at β (K .F-ob (F'' , X'')))
    ( cong (λ h → at α (K .F-ob (F'' , X'')) (F .F-hom h v)) (K .F-seq (α ,, f) (β ,, g))
    ∙ cong (at α (K .F-ob (F'' , X''))) (funExt⁻ (F .F-seq (K .F-hom (α ,, f)) (K .F-hom (β ,, g))) v)
    ∙ sym (funExt⁻ (nat α (K .F-hom (β ,, g))) (F .F-hom (K .F-hom (α ,, f)) v)))

------------------------------------------------------------------------
-- Syntax

record Mon : Type₁
record Cont : Type₁

record Mon where
  inductive
  pattern
  constructor mon
  field
    P  : hSet ℓ-zero
    R  : ⟨ P ⟩ → Cont
    PX : hSet ℓ-zero

record Cont where
  inductive
  eta-equality
  constructor _◃_
  field
    S : hSet ℓ-zero
    M : ⟨ S ⟩ → Mon

open Mon
open Cont

-- all occurrences: positions of X, then occurrences of F
Occ : hSet ℓ-zero → hSet ℓ-zero → hSet ℓ-zero
Occ PX P = (⟨ PX ⟩ ⊎ ⟨ P ⟩) , isSet⊎ (str PX) (str P)

------------------------------------------------------------------------
-- Extensions

⟦_⟧m : Mon → Functor 𝔻 (SET ℓ-zero)
⟦_⟧c : Cont → Functor 𝔻 (SET ℓ-zero)
⟦ mon P R PX ⟧m = ΠF (Occ PX P) (⊎.rec (λ _ → SndF) (λ p → appFX ⟦ R p ⟧c))
⟦ H ⟧c = ΣF (S H) λ s → ⟦ M H s ⟧m

-- every monomial is connected
connectedMon : (Γ : Mon) → isContr ⟨ ⟦ Γ ⟧m .F-ob (fst 𝔻-terminal) ⟩
connectedMon (mon P R PX) = isContrΠ λ { (inl _) → isContrUnit ; (inr _) → isContrUnit }

------------------------------------------------------------------------
-- Products: ⊗ concatenates both kinds of occurrences

_⊗_ : Mon → Mon → Mon
Γ ⊗ Δ = mon ((⟨ P Γ ⟩ ⊎ ⟨ P Δ ⟩) , isSet⊎ (str (P Γ)) (str (P Δ))) (⊎.rec (R Γ) (R Δ))
            ((⟨ PX Γ ⟩ ⊎ ⟨ PX Δ ⟩) , isSet⊎ (str (PX Γ)) (str (PX Δ)))

_⊗C_ : Mon → Cont → Cont
Γ ⊗C H = S H ◃ λ s → Γ ⊗ M H s

------------------------------------------------------------------------
-- Morphisms
--
--   f.S : H.S → J.S
--   f.X : (s : H.S) → (J.M (f.S s)).PX → (H.M s).PX
--   f.P : (s : H.S) → (J.M (f.S s)).P → (H.M s).P
--   f.R : (s : H.S) (q : (J.M (f.S s)).P)
--       → H.M s ⊗C (H.M s).R (f.P s q)  ⇒  (J.M (f.S s)).R q

record _⇒_ (H J : Cont) : Type where
  inductive
  eta-equality
  field
    S : ⟨ Cont.S H ⟩ → ⟨ Cont.S J ⟩
    X : (s : ⟨ Cont.S H ⟩) → ⟨ Mon.PX (Cont.M J (S s)) ⟩ → ⟨ Mon.PX (Cont.M H s) ⟩
    P : (s : ⟨ Cont.S H ⟩) → ⟨ Mon.P (Cont.M J (S s)) ⟩ → ⟨ Mon.P (Cont.M H s) ⟩
    R : (s : ⟨ Cont.S H ⟩) (q : ⟨ Mon.P (Cont.M J (S s)) ⟩)
      → (Cont.M H s ⊗C Mon.R (Cont.M H s) (P s q)) ⇒ Mon.R (Cont.M J (S s)) q
