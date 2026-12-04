{-# OPTIONS --cubical #-}

module Data.2Cont.Example where

open import Prelude
open import Data.2Cont.Base renaming (_+_+_ to ⟪_,_,_⟫)
open import Data.2Cont.Morphism

------------------------------------------------------------------------
-- The second-order polymorphic function
--
--   α : X × F X → F (X × X)
--   α (x , u) = F₁ (λ y → (x , y)) u
--
-- as a morphism of second-order containers. The inner morphism, acting
-- underneath F, needs the x of the enclosing monomial: without the
-- monomial M s it could only see y, and would only give (y , y).

-- h (f , x) = x
Xᶜ : 2Cont
Xᶜ = ⊤ ◃ λ _ → ⟪ ⊤ , ⊥ , (λ ()) ⟫

-- h (f , x) = x × x
X×Xᶜ : 2Cont
X×Xᶜ = ⊤ ◃ λ _ → ⟪ Bool , ⊥ , (λ ()) ⟫

-- h (f , x) = x × f (x)
X×FXᶜ : 2Cont
X×FXᶜ = ⊤ ◃ λ _ → ⟪ ⊤ , ⊤ , (λ _ → Xᶜ) ⟫

-- h (f , x) = f (x × x)
F[X×X]ᶜ : 2Cont
F[X×X]ᶜ = ⊤ ◃ λ _ → ⟪ ⊥ , ⊤ , (λ _ → X×Xᶜ) ⟫

-- The inner morphism. Its source 2Cont.M X×FXᶜ tt ⋉ Xᶜ has the x-positions
-- inj₁ tt (the outer x) and inj₂ tt (the inner y).

pairᶜ : 2Cont.M X×FXᶜ tt ⋉ Xᶜ →²ᶜ X×Xᶜ
pairᶜ = (λ _ → tt)
      ◃ (λ _ → λ { true → inj₁ tt ; false → inj₂ tt })
      + (λ _ ())
      + λ _ ()

αᶜ : X×FXᶜ →²ᶜ F[X×X]ᶜ
αᶜ = (λ _ → tt) ◃ (λ _ ()) + (λ _ _ → tt) + λ _ _ → pairᶜ

-- Sanity check: on the outer x and the inner y, the inner morphism
-- produces the pair (x , y).

module _ (X : Type) (F : Type → Type) {F₁ : {A B : Type} → (A → B) → F A → F B}
         (x y : X) (u : F (2⟦ Xᶜ ⟧ F X)) where

  inner : 2⟦ X×Xᶜ ⟧ F X
  inner = ⟦ pairᶜ ⟧→²ᶜ X F {F₁}
            (2pair (2Cont.M X×FXᶜ tt) Xᶜ {F} {X} ((λ _ → x) , λ _ → u) (tt , (λ _ → y) , λ ()))

  inner-fst : proj₁ (proj₂ inner) true ≡ x
  inner-fst = refl

  inner-snd : proj₁ (proj₂ inner) false ≡ y
  inner-snd = refl
