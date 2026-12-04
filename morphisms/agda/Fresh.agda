{-# OPTIONS --cubical #-}

-- The fresh element lemma (Lemma 7 of the note), for an object δ with
-- coproducts δ + A:
--
--   ∫_A C(δ,A) → L A A   ≅   ∫_A L A (δ + A)
--
-- For families A : I → Set and δ = δ_i this is
--   ∫_A (A i → L A A)  ≅  ∫_A L A (A + δ_i),
-- since C(δ_i , A) ≅ A i.  The extra δ goes into the covariant argument.
--
--   y A   = L inr (δ + A) (x (δ + A) inl)    use the fresh element inl
--   x A a = L A (case a id) (y A)            send the fresh element to a

module Fresh where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Ends
open import Shift using (CoprodWith ; module CoprodWith ; module CoprodLaws)

open Category hiding (_∘_ ; _⋆_)
open Functor
open Iso
open Prof

private
  variable
    ℓC ℓC' ℓ : Level

------------------------------------------------------------------------
-- Profunctors with their laws

record Laws {C : Category ℓC ℓC'} (L : Prof C ℓ) : Type (ℓ-max (ℓ-max ℓC ℓC') ℓ) where
  field
    lmap-id  : ∀ {x y} (p : P L x y) → lmap L (C .id) p ≡ p
    rmap-id  : ∀ {x y} (p : P L x y) → rmap L (C .id) p ≡ p
    lmap-seq : ∀ {x x' x'' y} (f : C [ x'' , x' ]) (g : C [ x' , x ]) (p : P L x y)
             → lmap L (f ⋆⟨ C ⟩ g) p ≡ lmap L f (lmap L g p)
    rmap-seq : ∀ {x y y' y''} (f : C [ y , y' ]) (g : C [ y' , y'' ]) (p : P L x y)
             → rmap L (f ⋆⟨ C ⟩ g) p ≡ rmap L g (rmap L f p)
    lrmap    : ∀ {x x' y y'} (f : C [ x' , x ]) (g : C [ y , y' ]) (p : P L x y)
             → lmap L f (rmap L g p) ≡ rmap L g (lmap L f p)

------------------------------------------------------------------------
-- The fresh element lemma

module _ {C : Category ℓC ℓC'} (δ : C .ob) (+δ : CoprodWith C δ)
         (L : Prof C ℓ) (laws : Laws L) where

  open CoprodWith +δ
  open CoprodLaws +δ
  open Laws laws
  private
    _⋆_ = Category._⋆_ C
    infixr 9 _⋆_
    _⁻¹ : ∀ {ℓA} {A : Type ℓA} {a b : A} → a ≡ b → b ≡ a
    p ⁻¹ = sym p
    infix 40 _⁻¹

  -- the shifted profunctor  L A (δ + A)
  Lδ : Prof C ℓ
  P Lδ x y = P L x (plus y)
  isSetP Lδ = isSetP L
  lmap Lδ f = lmap L f
  rmap Lδ g = rmap L (plusF .F-hom g)

  fresh : Iso (End (cov (C [ δ ,-]) ⇒P L)) (End Lδ)
  -- use the fresh element inl, then restrict along inr
  fun fresh x =
    wedge (λ A → lmap L inr (at x (plus A) inl))
          (λ {A} {B} f →
              lrmap inr (plusF .F-hom f) _ ⁻¹
            ∙ cong (lmap L inr) (funExt⁻ (nat x (plusF .F-hom f)) inl)
            ∙ cong (λ u → lmap L inr (lmap L (plusF .F-hom f) (at x (plus B) u)))
                   (βl inl (f ⋆ inr))
            ∙ lmap-seq inr (plusF .F-hom f) _ ⁻¹
            ∙ cong (λ g → lmap L g (at x (plus B) inl)) (βr inl (f ⋆ inr))
            ∙ lmap-seq f inr _)
  -- send the fresh element to a
  inv fresh y =
    wedge (λ A a → rmap L (case a (C .id)) (at y A))
          (λ {A} {B} f → funExt λ a →
              rmap-seq (case a (C .id)) f _ ⁻¹
            ∙ cong (λ g → rmap L g (at y A)) (shift-sq a f ⁻¹)
            ∙ rmap-seq (plusF .F-hom f) (case (a ⋆ f) (C .id)) _
            ∙ cong (rmap L (case (a ⋆ f) (C .id))) (nat y f)
            ∙ lrmap f (case (a ⋆ f) (C .id)) _ ⁻¹)
  rightInv fresh y = End≡ λ A →
      lrmap inr (case inl (C .id)) _
    ∙ cong (rmap L (case inl (C .id))) (nat y inr ⁻¹)
    ∙ rmap-seq (plusF .F-hom inr) (case inl (C .id)) _ ⁻¹
    ∙ cong (λ g → rmap L g (at y A)) shift-id
    ∙ rmap-id (at y A)
  leftInv fresh x = End≡ λ A → funExt λ a →
      lrmap inr (case a (C .id)) _ ⁻¹
    ∙ cong (lmap L inr) (funExt⁻ (nat x (case a (C .id))) inl)
    ∙ cong (λ u → lmap L inr (lmap L (case a (C .id)) (at x A u))) (βl a (C .id))
    ∙ lmap-seq inr (case a (C .id)) _ ⁻¹
    ∙ cong (λ g → lmap L g (at x A a)) (βr a (C .id))
    ∙ lmap-id (at x A a)
