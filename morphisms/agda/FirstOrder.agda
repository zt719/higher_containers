{-# OPTIONS --cubical #-}

-- First-order containers and the representation theorem
-- (Section 1.1 of the note):
--
--   ∫_X H X → J X
--   ≅ (s : H.S) → ∫_X (H.P s → X) → J X        map out of Σ
--   ≅ (s : H.S) → J (H.P s)                     Yoneda
--   = (s : H.S) → Σ (t : J.S). J.P t → H.P s
--   ≅ H ⇒ J                                     TAC

module FirstOrder where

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
open import Yoneda

open Category hiding (_∘_)
open Iso

------------------------------------------------------------------------
-- Containers

record Cont : Type₁ where
  constructor _◃_
  field
    S : hSet ℓ-zero
    P : ⟨ S ⟩ → hSet ℓ-zero

open Cont

-- The extension  H X = Σ (s : H.S). H.P s → X,
-- as a sum of representables.

⟦_⟧ : Cont → Functor (SET ℓ-zero) (SET ℓ-zero)
⟦ H ⟧ = ΣF (H .S) λ s → SET ℓ-zero [ H .P s ,-]

------------------------------------------------------------------------
-- Morphisms, read off from the derivation below

record _⇒_ (H J : Cont) : Type where
  field
    -- inside the record, S and P refer to the fields being declared
    S : ⟨ Cont.S H ⟩ → ⟨ Cont.S J ⟩                                    -- shapes forwards
    P : (s : ⟨ Cont.S H ⟩) → ⟨ Cont.P J (S s) ⟩ → ⟨ Cont.P H s ⟩       -- positions backwards

open _⇒_

-- TAC, together with reading the result as a record
TAC : (H J : Cont)
    → Iso ((s : ⟨ H .S ⟩) → Σ ⟨ J .S ⟩ λ t → ⟨ J .P t ⟩ → ⟨ H .P s ⟩) (H ⇒ J)
TAC H J = compIso Σ-Π-Iso record-iso
  where
  record-iso : Iso _ (H ⇒ J)
  fun record-iso (f , g) = record { S = f ; P = g }
  inv record-iso m = m .S , m .P
  rightInv record-iso m = refl
  leftInv record-iso (f , g) = refl

------------------------------------------------------------------------
-- The representation theorem

representation : (H J : Cont) → Iso (Nat ⟦ H ⟧ ⟦ J ⟧) (H ⇒ J)
representation H J =
  Nat ⟦ H ⟧ ⟦ J ⟧
    Iso⟨ mapOutΣ (H .S) (λ s → SET ℓ-zero [ H .P s ,-]) ⟦ J ⟧ ⟩
  ((s : ⟨ H .S ⟩) → Nat (SET ℓ-zero [ H .P s ,-]) ⟦ J ⟧)
    Iso⟨ codomainIsoDep (λ s → yoneda (H .P s) ⟦ J ⟧) ⟩
  ((s : ⟨ H .S ⟩) → Σ ⟨ J .S ⟩ λ t → ⟨ J .P t ⟩ → ⟨ H .P s ⟩)
    Iso⟨ TAC H J ⟩
  (H ⇒ J) ∎Iso
