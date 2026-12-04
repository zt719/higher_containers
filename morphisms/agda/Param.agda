{-# OPTIONS --cubical #-}

-- Ends depending on a parameter, Fubini, and isos under an end
-- (used for the steps "under ∫_A" in the key lemma).
--
-- A parametrised profunctor gives, for each a⁻ a⁺ in D, a profunctor
-- on C, with actions of D that commute with those of C.  Its end over
-- C is then a profunctor on D:
--
--   (∫_x Q a⁻ a⁺ x x)  :  D^op × D → Set

module Param where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category

open import Ends

open Category hiding (_∘_)
open Iso
open Prof

private
  variable
    ℓC ℓC' ℓD ℓD' ℓ ℓ' : Level

------------------------------------------------------------------------
-- Parametrised profunctors

record PProf (D : Category ℓD ℓD') (C : Category ℓC ℓC') ℓ
  : Type (ℓ-max (ℓ-max (ℓ-max ℓD ℓD') (ℓ-max ℓC ℓC')) (ℓ-suc ℓ)) where
  field
    Q    : D .ob → D .ob → Prof C ℓ
    dl   : ∀ {a a' b x y} → D [ a' , a ] → P (Q a b) x y → P (Q a' b) x y
    dr   : ∀ {a b b' x y} → D [ b , b' ] → P (Q a b) x y → P (Q a b') x y
    dl-l : ∀ {a a' b x x' y} (f : D [ a' , a ]) (g : C [ x' , x ]) (p : P (Q a b) x y)
         → dl f (lmap (Q a b) g p) ≡ lmap (Q a' b) g (dl f p)
    dl-r : ∀ {a a' b x y y'} (f : D [ a' , a ]) (g : C [ y , y' ]) (p : P (Q a b) x y)
         → dl f (rmap (Q a b) g p) ≡ rmap (Q a' b) g (dl f p)
    dr-l : ∀ {a b b' x x' y} (f : D [ b , b' ]) (g : C [ x' , x ]) (p : P (Q a b) x y)
         → dr f (lmap (Q a b) g p) ≡ lmap (Q a b') g (dr f p)
    dr-r : ∀ {a b b' x y y'} (f : D [ b , b' ]) (g : C [ y , y' ]) (p : P (Q a b) x y)
         → dr f (rmap (Q a b) g p) ≡ rmap (Q a b') g (dr f p)

open PProf

module _ {D : Category ℓD ℓD'} {C : Category ℓC ℓC'} where

  -- the end over C, as a profunctor on D
  EndC : PProf D C ℓ → Prof D (ℓ-max (ℓ-max ℓC ℓC') ℓ)
  P (EndC Q') a b = End (Q Q' a b)
  isSetP (EndC Q') = isSetEnd _
  lmap (EndC Q') f α =
    wedge (λ x → dl Q' f (at α x))
          (λ g → sym (dl-r Q' f g _) ∙ cong (dl Q' f) (nat α g) ∙ dl-l Q' f g _)
  rmap (EndC Q') f α =
    wedge (λ x → dr Q' f (at α x))
          (λ g → sym (dr-r Q' f g _) ∙ cong (dr Q' f) (nat α g) ∙ dr-l Q' f g _)

  -- the end over D, as a profunctor on C
  EndD : PProf D C ℓ → Prof C (ℓ-max (ℓ-max ℓD ℓD') ℓ)
  P (EndD Q') x y = End (Dprof x y)
    where
    Dprof : C .ob → C .ob → Prof D _
    P (Dprof x y) a b = P (Q Q' a b) x y
    isSetP (Dprof x y) = isSetP (Q Q' _ _)
    lmap (Dprof x y) = dl Q'
    rmap (Dprof x y) = dr Q'
  isSetP (EndD Q') = isSetEnd _
  lmap (EndD Q') g α =
    wedge (λ a → lmap (Q Q' a a) g (at α a))
          (λ f → dr-l Q' f g _ ∙ cong (lmap (Q Q' _ _) g) (nat α f) ∙ sym (dl-l Q' f g _))
  rmap (EndD Q') g α =
    wedge (λ a → rmap (Q Q' a a) g (at α a))
          (λ f → dr-r Q' f g _ ∙ cong (rmap (Q Q' _ _) g) (nat α f) ∙ sym (dl-r Q' f g _))

  ----------------------------------------------------------------------
  -- Fubini:  ∫_a ∫_x Q a a x x  ≅  ∫_x ∫_a Q a a x x

  fubini : (Q' : PProf D C ℓ) → Iso (End (EndC Q')) (End (EndD Q'))
  fun (fubini Q') α =
    wedge (λ x → wedge (λ a → at (at α a) x) (λ f → cong (λ β → at β x) (nat α f)))
          (λ g → End≡ λ a → nat (at α a) g)
  inv (fubini Q') β =
    wedge (λ a → wedge (λ x → at (at β x) a) (λ g → cong (λ γ → at γ a) (nat β g)))
          (λ f → End≡ λ x → nat (at β x) f)
  rightInv (fubini Q') β = End≡ λ x → End≡ λ a → refl
  leftInv (fubini Q') α = End≡ λ a → End≡ λ x → refl

------------------------------------------------------------------------
-- Natural isos lift under an end

module _ {D : Category ℓD ℓD'} where

  record NatIso (E₁ : Prof D ℓ) (E₂ : Prof D ℓ') : Type (ℓ-max (ℓ-max ℓD ℓD') (ℓ-max ℓ ℓ')) where
    field
      isoAt  : ∀ a b → Iso (P E₁ a b) (P E₂ a b)
      fun-l  : ∀ {a a' b} (f : D [ a' , a ]) (e : P E₁ a b)
             → fun (isoAt a' b) (lmap E₁ f e) ≡ lmap E₂ f (fun (isoAt a b) e)
      fun-r  : ∀ {a b b'} (f : D [ b , b' ]) (e : P E₁ a b)
             → fun (isoAt a b') (rmap E₁ f e) ≡ rmap E₂ f (fun (isoAt a b) e)

  open NatIso

  endCong : {E₁ : Prof D ℓ} {E₂ : Prof D ℓ'} → NatIso E₁ E₂ → Iso (End E₁) (End E₂)
  fun (endCong φ) α =
    wedge (λ a → fun (isoAt φ a a) (at α a))
          (λ f → sym (fun-r φ f _) ∙ cong (fun (isoAt φ _ _)) (nat α f) ∙ fun-l φ f _)
  inv (endCong {E₂ = E₂} φ) β =
    wedge (λ a → inv (isoAt φ a a) (at β a))
          (λ {a} {b} f →
              sym (leftInv (isoAt φ a b) _)
            ∙ cong (inv (isoAt φ a b))
                ( fun-r φ f _
                ∙ cong (rmap E₂ f) (rightInv (isoAt φ a a) _)
                ∙ nat β f
                ∙ cong (lmap E₂ f) (sym (rightInv (isoAt φ b b) _))
                ∙ sym (fun-l φ f _))
            ∙ leftInv (isoAt φ a b) _)
  rightInv (endCong φ) β = End≡ λ a → rightInv (isoAt φ a a) _
  leftInv (endCong φ) α = End≡ λ a → leftInv (isoAt φ a a) _
