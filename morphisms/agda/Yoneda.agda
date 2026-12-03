{-# OPTIONS --cubical #-}

-- Yoneda in end form (Section 2.3 of the note):
--
--   ∫_X C(A,X) → K X  ≅  K A
--
-- and the first basic fact: a map out of a Σ is a Π of maps.

module Yoneda where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Ends

open Category hiding (_∘_)
open Functor
open Iso

private
  variable
    ℓC ℓC' ℓ ℓ' : Level

module _ {C : Category ℓC ℓC'} where

  ----------------------------------------------------------------------
  -- Yoneda:  ∫_X C(A,X) → K X ≅ K A
  --   α ↦ α A id,   k ↦ λ X f. K f k

  yoneda : (A : C .ob) (K : Functor C (SET ℓ))
         → Iso (Nat (C [ A ,-]) K) ⟨ K .F-ob A ⟩
  fun (yoneda A K) α = at α A (C .id)
  inv (yoneda A K) k =
    wedge (λ X f → K .F-hom f k)
          (λ f → funExt λ u → sym (funExt⁻ (K .F-seq u f) k))
  rightInv (yoneda A K) k = funExt⁻ (K .F-id) k
  leftInv (yoneda A K) α = End≡ λ X → funExt λ u →
      funExt⁻ (nat α u) (C .id)
    ∙ cong (at α X) (C .⋆IdL u)

  ----------------------------------------------------------------------
  -- Map out of Σ:  ∫_X (Σ s. K s X) → L X  ≅  (s : S) → ∫_X K s X → L X

  mapOutΣ : (S : hSet ℓ) (K : ⟨ S ⟩ → Functor C (SET ℓ)) (L : Functor C (SET ℓ'))
          → Iso (Nat (ΣF S K) L) ((s : ⟨ S ⟩) → Nat (K s) L)
  fun (mapOutΣ S K L) α s =
    wedge (λ X k → at α X (s , k))
          (λ f → funExt λ k → funExt⁻ (nat α f) (s , k))
  inv (mapOutΣ S K L) β =
    wedge (λ X (s , k) → at (β s) X k)
          (λ f → funExt λ (s , k) → funExt⁻ (nat (β s) f) k)
  rightInv (mapOutΣ S K L) β = funExt λ s → End≡ λ X → refl
  leftInv (mapOutΣ S K L) α = End≡ λ X → refl
