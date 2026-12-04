{-# OPTIONS --cubical #-}

-- Isomorphisms and univalence, built directly on Agda's cubical builtins
-- (ported from the cubical library's Cubical.Foundations.Isomorphism and
-- Cubical.Foundations.Univalence).

module Univalence where

open import Agda.Primitive using (_⊔_)
open import Prelude
open import Agda.Builtin.Cubical.Glue public
  using (isEquiv; equiv-proof; _≃_; primGlue)

private
  variable
    A B : Type ℓ

record Iso (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  no-eta-equality
  constructor iso
  field
    fun : A → B
    inv : B → A
    rightInv : (b : B) → fun (inv b) ≡ b
    leftInv  : (a : A) → inv (fun a) ≡ a

module _ (e : Iso A B) where
  open Iso e renaming (fun to f ; inv to g ; rightInv to s ; leftInv to t)

  private
    module _ (y : B) (x0 x1 : A) (p0 : f x0 ≡ y) (p1 : f x1 ≡ y) where
      fill0 : I → I → A
      fill0 i = hfill (λ k → λ { (i = i1) → t x0 k
                               ; (i = i0) → g y })
                      (inS (g (p0 (~ i))))

      fill1 : I → I → A
      fill1 i = hfill (λ k → λ { (i = i1) → t x1 k
                               ; (i = i0) → g y })
                      (inS (g (p1 (~ i))))

      fill2 : I → I → A
      fill2 i = hfill (λ k → λ { (i = i1) → fill1 k i1
                               ; (i = i0) → fill0 k i1 })
                      (inS (g y))

      p : x0 ≡ x1
      p i = fill2 i i1

      sq : I → I → A
      sq i j = hcomp (λ k → λ { (i = i1) → fill1 j (~ k)
                              ; (i = i0) → fill0 j (~ k)
                              ; (j = i1) → t (fill2 i i1) (~ k)
                              ; (j = i0) → g y })
                     (fill2 i j)

      sq1 : I → I → B
      sq1 i j = hcomp (λ k → λ { (i = i1) → s (p1 (~ j)) k
                               ; (i = i0) → s (p0 (~ j)) k
                               ; (j = i1) → s (f (p i)) k
                               ; (j = i0) → s y k })
                      (f (sq i j))

      lemIso : _≡_ {A = Σ A (λ x → f x ≡ y)} (x0 , p0) (x1 , p1)
      lemIso i = p i , λ j → sq1 i (~ j)

  isoToIsEquiv : isEquiv f
  isoToIsEquiv .equiv-proof y = (g y , s y) , λ z → lemIso y (g y) (fst z) (s y) (snd z)

  isoToEquiv : A ≃ B
  isoToEquiv = f , isoToIsEquiv

idIsEquiv : (A : Type ℓ) → isEquiv (λ (a : A) → a)
idIsEquiv A .equiv-proof y =
  (y , refl) , λ z i → proj₂ z (~ i) , λ j → proj₂ z (~ i ∨ j)

idEquiv : (A : Type ℓ) → A ≃ A
idEquiv A = (λ a → a) , idIsEquiv A

ua : {A B : Type ℓ} → A ≃ B → A ≡ B
ua {A = A} {B = B} e i =
  primGlue B (λ { (i = i0) → A ; (i = i1) → B })
             (λ { (i = i0) → e ; (i = i1) → idEquiv B })

isoToPath : Iso A B → A ≡ B
isoToPath e = ua (isoToEquiv e)
