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

  ----------------------------------------------------------------------
  -- Coyoneda:  K A ≅ ∫^X K X × C(X,A)
  --   (X , k , f) ↦ K f k,   k ↦ (A , k , id)

  module _ (K : Functor C (SET ℓ)) (A : C .ob) where

    -- the integrand  (X⁻ , X⁺) ↦ K X⁺ × C(X⁻ , A)
    CoY : Prof C (ℓ-max ℓ ℓC')
    Prof.P CoY x y = ⟨ K .F-ob y ⟩ × C [ x , A ]
    Prof.isSetP CoY = isSet× (str (K .F-ob _)) (C .isSetHom)
    Prof.lmap CoY f (k , g) = k , (f ⋆⟨ C ⟩ g)
    Prof.rmap CoY f (k , g) = K .F-hom f k , g

    coyoneda-fun : Coend CoY → ⟨ K .F-ob A ⟩
    coyoneda-fun (ι x (k , g)) = K .F-hom g k
    coyoneda-fun (glue f (k , g) i) = funExt⁻ (K .F-seq f g) k i
    coyoneda-fun (squash a b p q i j) =
      str (K .F-ob A) (coyoneda-fun a) (coyoneda-fun b)
        (cong coyoneda-fun p) (cong coyoneda-fun q) i j

    coyoneda : Iso ⟨ K .F-ob A ⟩ (Coend CoY)
    fun coyoneda k = ι A (k , C .id)
    inv coyoneda = coyoneda-fun
    leftInv coyoneda k = funExt⁻ (K .F-id) k
    rightInv coyoneda = go
      where
      go : (c : Coend CoY) → ι A (coyoneda-fun c , C .id) ≡ c
      go (ι x (k , g)) = sym (glue g (k , C .id)) ∙ cong (λ h → ι {P' = CoY} x (k , h)) (C .⋆IdR g)
      go (glue f k i) = isProp→PathP (λ i → squash (ι A (coyoneda-fun (glue f k i) , C .id)) (glue f k i))
                          (go (ι _ _)) (go (ι _ _)) i
      go (squash a b p q i j) =
        isOfHLevel→isOfHLevelDep 2 (λ c → isProp→isSet (squash (ι A (coyoneda-fun c , C .id)) c))
          (go a) (go b) (cong go p) (cong go q) (squash a b p q) i j
