{-# OPTIONS --cubical #-}

-- The shift lemma (Lemma 6 of the note).  For c with coproducts c + d,
--
--   ∫_d C(c,d) × K d → L d   ≅   ∫_d K d → L (c + d)
--
-- From left to right, use the generic map inl : c → c + d;
-- from right to left, every u : c → d factors through it via case u id.

module Shift where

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

open Category hiding (_∘_ ; _⋆_)
open Functor
open Iso

private
  variable
    ℓC ℓC' ℓ ℓ' : Level

------------------------------------------------------------------------
-- Pointwise product of functors into Set

module _ {C : Category ℓC ℓC'} where

  _×F_ : Functor C (SET ℓ) → Functor C (SET ℓ') → Functor C (SET (ℓ-max ℓ ℓ'))
  F-ob (K ×F L) X = (⟨ K .F-ob X ⟩ × ⟨ L .F-ob X ⟩) , isSet× (str (K .F-ob X)) (str (L .F-ob X))
  F-hom (K ×F L) f (k , l) = K .F-hom f k , L .F-hom f l
  F-id (K ×F L) = funExt λ (k , l) → ΣPathP (funExt⁻ (K .F-id) k , funExt⁻ (L .F-id) l)
  F-seq (K ×F L) f g = funExt λ (k , l) →
    ΣPathP (funExt⁻ (K .F-seq f g) k , funExt⁻ (L .F-seq f g) l)

------------------------------------------------------------------------
-- Coproducts with a fixed object c

record CoprodWith (C : Category ℓC ℓC') (c : C .ob) : Type (ℓ-max ℓC ℓC') where
  field
    plus  : C .ob → C .ob
    inl   : ∀ {d} → C [ c , plus d ]
    inr   : ∀ {d} → C [ d , plus d ]
    case  : ∀ {d z} → C [ c , z ] → C [ d , z ] → C [ plus d , z ]
    βl    : ∀ {d z} (f : C [ c , z ]) (g : C [ d , z ]) → inl ⋆⟨ C ⟩ case f g ≡ f
    βr    : ∀ {d z} (f : C [ c , z ]) (g : C [ d , z ]) → inr ⋆⟨ C ⟩ case f g ≡ g
    uniq  : ∀ {d z} {f : C [ c , z ]} {g : C [ d , z ]} (h : C [ plus d , z ])
          → inl ⋆⟨ C ⟩ h ≡ f → inr ⋆⟨ C ⟩ h ≡ g → h ≡ case f g

  -- two maps out of c + d are equal if they agree on inl and inr
  ext : ∀ {d z} (h h' : C [ plus d , z ])
      → inl ⋆⟨ C ⟩ h ≡ inl ⋆⟨ C ⟩ h' → inr ⋆⟨ C ⟩ h ≡ inr ⋆⟨ C ⟩ h' → h ≡ h'
  ext h h' p q = uniq h p q ∙ sym (uniq h' refl refl)

  -- the functor  c + -
  plusF : Functor C C
  F-ob plusF = plus
  F-hom plusF f = case inl (f ⋆⟨ C ⟩ inr)
  F-id plusF = sym (uniq (C .id) (C .⋆IdR _) (C .⋆IdR _ ∙ sym (C .⋆IdL _)))
  F-seq plusF {x} {y} {z} f g =
    sym (uniq {f = inl} {g = (f ⋆⟨ C ⟩ g) ⋆⟨ C ⟩ inr} (A ⋆⟨ C ⟩ B)
      (sym (C .⋆Assoc inl A B) ∙ cong (λ h → h ⋆⟨ C ⟩ B) (βl inl (f ⋆⟨ C ⟩ inr))
        ∙ βl inl (g ⋆⟨ C ⟩ inr))
      (sym (C .⋆Assoc inr A B) ∙ cong (λ h → h ⋆⟨ C ⟩ B) (βr inl (f ⋆⟨ C ⟩ inr))
        ∙ C .⋆Assoc f inr B ∙ cong (λ h → f ⋆⟨ C ⟩ h) (βr inl (g ⋆⟨ C ⟩ inr))
        ∙ sym (C .⋆Assoc f g inr)))
    where
    A : C [ plus x , plus y ]
    A = case inl (f ⋆⟨ C ⟩ inr)
    B : C [ plus y , plus z ]
    B = case inl (g ⋆⟨ C ⟩ inr)

------------------------------------------------------------------------
-- Two identities for maps out of c + d

module CoprodLaws {C : Category ℓC ℓC'} {c : C .ob} (+c : CoprodWith C c) where

  open CoprodWith +c

  private
    _⋆_ = Category._⋆_ C
    infixr 9 _⋆_

  -- (c + f) ⋆ case (u ⋆ f) id  ≡  case u id ⋆ f
  shift-sq : ∀ {d d'} (u : C [ c , d ]) (f : C [ d , d' ])
           → plusF .F-hom f ⋆ case (u ⋆ f) (C .id) ≡ case u (C .id) ⋆ f
  shift-sq {d} {d'} u f = ext _ _
    (sym (C .⋆Assoc inl A B) ∙ cong (_⋆ B) (βl inl (f ⋆ inr)) ∙ βl (u ⋆ f) (C .id)
      ∙ cong (_⋆ f) (sym (βl u (C .id))) ∙ C .⋆Assoc inl (case u (C .id)) f)
    (sym (C .⋆Assoc inr A B) ∙ cong (_⋆ B) (βr inl (f ⋆ inr))
      ∙ C .⋆Assoc f inr B ∙ cong (f ⋆_) (βr (u ⋆ f) (C .id)) ∙ C .⋆IdR f
      ∙ sym (C .⋆IdL f) ∙ cong (_⋆ f) (sym (βr u (C .id)))
      ∙ C .⋆Assoc inr (case u (C .id)) f)
    where
    A : C [ plus d , plus d' ]
    A = case inl (f ⋆ inr)
    B : C [ plus d' , d' ]
    B = case (u ⋆ f) (C .id)

  -- (c + inr) ⋆ case inl id  ≡  id
  shift-id : ∀ {d} → plusF .F-hom (inr {d}) ⋆ case inl (C .id) ≡ C .id
  shift-id {d} = ext _ _
    (sym (C .⋆Assoc inl A B) ∙ cong (_⋆ B) (βl inl (inr ⋆ inr)) ∙ βl inl (C .id)
      ∙ sym (C .⋆IdR inl))
    (sym (C .⋆Assoc inr A B) ∙ cong (_⋆ B) (βr inl (inr ⋆ inr))
      ∙ C .⋆Assoc inr inr B ∙ cong (inr ⋆_) (βr inl (C .id)) ∙ C .⋆IdR inr
      ∙ sym (C .⋆IdR inr))
    where
    A : C [ plus d , plus (plus d) ]
    A = case inl (inr ⋆ inr)
    B : C [ plus (plus d) , plus d ]
    B = case inl (C .id)


------------------------------------------------------------------------
-- The shift lemma

module _ {C : Category ℓC ℓC'} (c : C .ob) (+c : CoprodWith C c)
         (K : Functor C (SET ℓ)) (L : Functor C (SET ℓ')) where

  open CoprodWith +c
  open CoprodLaws +c

  private
    _⋆_ = Category._⋆_ C
    infixr 9 _⋆_

  shift : Iso (Nat ((C [ c ,-]) ×F K) L) (Nat K (L ∘F plusF))
  -- use the generic element inl
  fun shift α =
    wedge (λ d k → at α (plus d) (inl , K .F-hom inr k))
          (λ {d} {d'} f → funExt λ k →
              funExt⁻ (nat α (plusF .F-hom f)) (inl , K .F-hom inr k)
            ∙ cong (at α (plus d'))
                (ΣPathP ( βl _ _
                        , sym (funExt⁻ (K .F-seq _ _) k)
                          ∙ cong (λ h → K .F-hom h k) (βr _ _)
                          ∙ funExt⁻ (K .F-seq _ _) k)))
  -- factor u through inl
  inv shift β =
    wedge (λ d (u , k) → L .F-hom (case u (C .id)) (at β d k))
          (λ {d} {d'} f → funExt λ (u , k) →
              sym (funExt⁻ (L .F-seq _ _) (at β d k))
            ∙ cong (λ h → L .F-hom h (at β d k)) (sym (shift-sq u f))
            ∙ funExt⁻ (L .F-seq _ _) (at β d k)
            ∙ cong (L .F-hom (case (u ⋆ f) (C .id))) (funExt⁻ (nat β f) k))
  rightInv shift β = End≡ λ d → funExt λ k →
      cong (L .F-hom (case inl (C .id))) (sym (funExt⁻ (nat β inr) k))
    ∙ sym (funExt⁻ (L .F-seq _ _) (at β d k))
    ∙ cong (λ h → L .F-hom h (at β d k)) shift-id
    ∙ funExt⁻ (L .F-id) (at β d k)
  leftInv shift α = End≡ λ d → funExt λ (u , k) →
      funExt⁻ (nat α (case u (C .id))) (inl , K .F-hom inr k)
    ∙ cong (at α d)
        (ΣPathP ( βl _ _
                , sym (funExt⁻ (K .F-seq _ _) k)
                  ∙ cong (λ h → K .F-hom h k) (βr _ _)
                  ∙ funExt⁻ (K .F-id) k))
