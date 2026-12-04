{-# OPTIONS --cubical #-}

-- Basic facts about ends and coends (Lemma 4 of the note):
--
--   (i)   map out of a coend:   (∫^X P X X) → L  ≅  ∫_X P X X → L
--   (iii) ends commute with Π, and with powers  A → -
--   (iv)  initial object:       ∫_X K X ≅ K 0     for covariant K
--   (v)   empty at 0:           P 0 0 empty  ⇒  ∫_X P X X empty

module Facts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Initial

open import Ends

open Category hiding (_∘_)
open Functor
open Iso
open Prof

private
  variable
    ℓC ℓC' ℓ ℓ' : Level

module _ {C : Category ℓC ℓC'} where

  ----------------------------------------------------------------------
  -- (i) Map out of a coend

  module _ (P' : Prof C ℓ) (L : hSet ℓ') where

    coend-rec : End (P' ⇒P constP L) → Coend P' → ⟨ L ⟩
    coend-rec α (ι x k) = at α x k
    coend-rec α (glue f k i) = funExt⁻ (nat α f) k i
    coend-rec α (squash a b p q i j) =
      str L (coend-rec α a) (coend-rec α b)
            (cong (coend-rec α) p) (cong (coend-rec α) q) i j

    mapOutCoend : Iso (Coend P' → ⟨ L ⟩) (End (P' ⇒P constP L))
    fun mapOutCoend h =
      wedge (λ x → h ∘ ι x) (λ f → funExt λ k → cong h (glue f k))
    inv mapOutCoend = coend-rec
    rightInv mapOutCoend α = End≡ λ x → refl
    leftInv mapOutCoend h = funExt go
      where
      go : (c : Coend P') → coend-rec (fun mapOutCoend h) c ≡ h c
      go (ι x k) = refl
      go (glue f k i) j = h (glue f k i)
      go (squash a b p q i j) =
        isOfHLevel→isOfHLevelDep 2 (λ c → isProp→isSet (str L _ (h c)))
          (go a) (go b) (cong go p) (cong go q) (squash a b p q) i j

  ----------------------------------------------------------------------
  -- (iii) Ends commute with Π (over a type not depending on X)

  ΠP : (A : Type ℓ') → (A → Prof C ℓ) → Prof C (ℓ-max ℓ' ℓ)
  P (ΠP A Q) x y = (a : A) → P (Q a) x y
  isSetP (ΠP A Q) = isSetΠ λ a → isSetP (Q a)
  lmap (ΠP A Q) f h a = lmap (Q a) f (h a)
  rmap (ΠP A Q) f h a = rmap (Q a) f (h a)

  endΠ : (A : Type ℓ') (Q : A → Prof C ℓ)
       → Iso (End (ΠP A Q)) ((a : A) → End (Q a))
  fun (endΠ A Q) α a = wedge (λ x → at α x a) (λ f → funExt⁻ (nat α f) a)
  inv (endΠ A Q) β = wedge (λ x a → at (β a) x) (λ f → funExt λ a → nat (β a) f)
  rightInv (endΠ A Q) β = funExt λ a → End≡ λ x → refl
  leftInv (endΠ A Q) α = End≡ λ x → refl

  -- powers:  ∫_X A → P X X  ≅  A → ∫_X P X X
  endPower : (A : hSet ℓ') (Q : Prof C ℓ)
           → Iso (End (constP A ⇒P Q)) (⟨ A ⟩ → End Q)
  fun (endPower A Q) α a = wedge (λ x → at α x a) (λ f → funExt⁻ (nat α f) a)
  inv (endPower A Q) β = wedge (λ x a → at (β a) x) (λ f → funExt λ a → nat (β a) f)
  rightInv (endPower A Q) β = funExt λ a → End≡ λ x → refl
  leftInv (endPower A Q) α = End≡ λ x → refl

  ----------------------------------------------------------------------
  -- (iv) The end of a covariant functor is its value at an initial object

  module _ (0C : Initial C) where

    private
      O = fst 0C
      ! : (y : C .ob) → C [ O , y ]
      ! y = fst (snd 0C y)
      !-unique : {y : C .ob} (f g : C [ O , y ]) → f ≡ g
      !-unique {y} f g = isContr→isProp (snd 0C y) f g

    endInitial : (K : Functor C (SET ℓ)) → Iso (End (cov K)) ⟨ K .F-ob O ⟩
    fun (endInitial K) α = at α O
    inv (endInitial K) k =
      wedge (λ y → K .F-hom (! y) k)
            (λ {x} {y} f → sym (funExt⁻ (K .F-seq (! x) f) k)
                         ∙ cong (λ g → K .F-hom g k) (!-unique _ _))
    rightInv (endInitial K) k =
      cong (λ g → K .F-hom g k) (!-unique _ (C .id)) ∙ funExt⁻ (K .F-id) k
    leftInv (endInitial K) α = End≡ λ y → nat α (! y)

    ----------------------------------------------------------------------
    -- (v) An end whose component at 0 is empty is empty

    endEmpty : (Q : Prof C ℓ) → ¬ P Q O O → ¬ End Q
    endEmpty Q h α = h (at α O)
