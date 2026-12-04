{-# OPTIONS --cubical #-}

-- Explicit ends and coends (Section 2 of the note).
--
-- A profunctor P : C^op × C → Set is given pointwise, P x⁻ x⁺, with its
-- actions on morphisms in the contravariant (lmap) and covariant (rmap)
-- argument.  The functor laws are not part of the record; lemmas that
-- need them take them from the functors involved.

module Ends where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open Category hiding (_∘_)
open Functor

private
  variable
    ℓC ℓC' ℓ ℓ' : Level

------------------------------------------------------------------------
-- Profunctors

record Prof (C : Category ℓC ℓC') ℓ : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-suc ℓ)) where
  no-eta-equality
  field
    P      : C .ob → C .ob → Type ℓ
    isSetP : ∀ {x y} → isSet (P x y)
    lmap   : ∀ {x x' y} → C [ x' , x ] → P x y → P x' y
    rmap   : ∀ {x y y'} → C [ y , y' ] → P x y → P x y'

open Prof

module _ {C : Category ℓC ℓC'} where

  ----------------------------------------------------------------------
  -- Ends:  ∫_X P X X  is the set of wedges.

  record End (P' : Prof C ℓ) : Type (ℓ-max (ℓ-max ℓC ℓC') ℓ) where
    constructor wedge
    field
      at  : (x : C .ob) → P P' x x
      nat : ∀ {x y} (f : C [ x , y ]) → rmap P' f (at x) ≡ lmap P' f (at y)

  open End public

  -- Wedges are equal if their components are: the wedge condition is a
  -- proposition because P' is set-valued.
  End≡ : {P' : Prof C ℓ} {a b : End P'}
       → (∀ x → at a x ≡ at b x) → a ≡ b
  End≡ {P' = P'} {a} {b} p i = wedge (λ x → p x i)
    (λ {x} {y} f → isProp→PathP
      (λ i → isSetP P' (rmap P' f (p x i)) (lmap P' f (p y i)))
      (nat a f) (nat b f) i)

  -- the set of wedges is a set
  isSetEnd : (P' : Prof C ℓ) → isSet (End P')
  isSetEnd P' = isOfHLevelRetractFromIso 2 EndΣIso
    (isSetΣ (isSetΠ λ x → isSetP P')
            (λ a → isProp→isSet (isPropImplicitΠ2 λ x y → isPropΠ λ f → isSetP P' _ _)))
    where
    EndΣIso : Iso (End P') (Σ ((x : C .ob) → P P' x x)
                    λ a → ∀ {x y} (f : C [ x , y ]) → rmap P' f (a x) ≡ lmap P' f (a y))
    Iso.fun EndΣIso α = at α , nat α
    Iso.inv EndΣIso (a , n) = wedge a n
    Iso.rightInv EndΣIso _ = refl
    Iso.leftInv EndΣIso _ = refl

  ----------------------------------------------------------------------
  -- Coends:  ∫^X P X X  as a set-truncated higher inductive type,
  --   (X , P f X k) ∼ (Y , P Y f k)   for f : X → Y, k : P Y X.

  data Coend (P' : Prof C ℓ) : Type (ℓ-max (ℓ-max ℓC ℓC') ℓ) where
    ι      : (x : C .ob) → P P' x x → Coend P'
    glue   : ∀ {x y} (f : C [ x , y ]) (k : P P' y x)
           → ι x (lmap P' f k) ≡ ι y (rmap P' f k)
    squash : isSet (Coend P')

  ----------------------------------------------------------------------
  -- Building profunctors

  -- a covariant functor, ignoring the contravariant argument
  cov : Functor C (SET ℓ) → Prof C ℓ
  P (cov K) x y = ⟨ K .F-ob y ⟩
  isSetP (cov K) = str (K .F-ob _)
  lmap (cov K) f k = k
  rmap (cov K) f = K .F-hom f

  -- a constant
  constP : hSet ℓ → Prof C ℓ
  P (constP A) x y = ⟨ A ⟩
  isSetP (constP A) = str A
  lmap (constP A) f a = a
  rmap (constP A) f a = a

  -- the function space   (P ⇒ Q) X⁻ X⁺ = P X⁺ X⁻ → Q X⁻ X⁺
  infixr 5 _⇒P_
  _⇒P_ : Prof C ℓ → Prof C ℓ' → Prof C (ℓ-max ℓ ℓ')
  P (A ⇒P B) x y = P A y x → P B x y
  isSetP (A ⇒P B) = isSetΠ λ _ → isSetP B
  lmap (A ⇒P B) f h = lmap B f ∘ h ∘ rmap A f
  rmap (A ⇒P B) g h = rmap B g ∘ h ∘ lmap A g

  -- Natural transformations between covariant functors, pointwise:
  --   ∫_X K X → L X
  Nat : Functor C (SET ℓ) → Functor C (SET ℓ') → Type _
  Nat K L = End (cov K ⇒P cov L)

----------------------------------------------------------------------
-- Σ of functors into Set:  (Σ s. K s) X = Σ (s : S). K s X

module _ {C : Category ℓC ℓC'} where

  ΣF : (S : hSet ℓ) → (⟨ S ⟩ → Functor C (SET ℓ)) → Functor C (SET ℓ)
  F-ob (ΣF S K) X = (Σ ⟨ S ⟩ λ s → ⟨ K s .F-ob X ⟩)
                  , isSetΣ (str S) (λ s → str (K s .F-ob X))
  F-hom (ΣF S K) f (s , k) = s , K s .F-hom f k
  F-id (ΣF S K) = funExt λ (s , k) → cong (s ,_) (funExt⁻ (K s .F-id) k)
  F-seq (ΣF S K) f g = funExt λ (s , k) → cong (s ,_) (funExt⁻ (K s .F-seq f g) k)
