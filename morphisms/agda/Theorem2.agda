{-# OPTIONS --cubical #-}

-- The representation theorem for second-order containers
-- (Section 4.3 of the note), from the key lemma:
--
--   ∫_F H F → J F
--   ≅ (s) → ∫_F Γ_s F → J F                              map out of Σ
--   ≅ (s) → Σ t. ∫_F Γ_s F → Θ_t F                       Γ_s connected
--   ≅ (s) → Σ t. (q) → ∫_F Γ_s F → F (Θ_t.R q F)         ends commute with Π
--   ≅ (s) → Σ t. (q) → Σ p. (s') → ∫_F (Γ_s ⊗ R_p.M s') F → Θ_t.R q F
--                                                         key lemma
--   ≅ (s) → Σ t. (q) → Σ p. ∫_F (Γ_s ⊗C R_p) F → Θ_t.R q F
--                                                         map out of Σ
--   ≅ (s) → Σ t. (q) → Σ p. Γ_s ⊗C R_p ⇒ Θ_t.R q         induction
--   ≅ H ⇒ J                                               TAC
--
-- The induction is split into two mutually recursive functions, on
-- containers and on monomials, so that it is structural.

module Theorem2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Ends
open import Yoneda using (mapOutΣ)
open import Sums using (connected)
open import Categories using (FUN ; FUN-terminal)
open import Cont2

open Iso

------------------------------------------------------------------------
-- The statement of the key lemma (Lemma 9 of the note)
--
--   ∫_F Γ F → F (K F)  ≅  Σ (p : Γ.P). (s : R_p.S) → ∫_F (Γ ⊗ R_p.M s) F → K F

KeyLemma : Type₁
KeyLemma = (Γ : Mon) (K : Functor FUN (SET ℓ-zero))
  → Iso (Nat ⟦ Γ ⟧m (appF K))
        (Σ ⟨ Mon.P Γ ⟩ λ p → (s : ⟨ Cont₂.S (Mon.R Γ p) ⟩)
           → Nat ⟦ Γ ⊗ Cont₂.M (Mon.R Γ p) s ⟧m K)

------------------------------------------------------------------------
-- TAC, together with reading the result as a record

TAC₂ : (S : hSet ℓ-zero) (M : ⟨ S ⟩ → Mon) (T : hSet ℓ-zero) (N : ⟨ T ⟩ → Mon)
  → Iso ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t → (q : ⟨ Mon.P (N t) ⟩) → Σ ⟨ Mon.P (M s) ⟩ λ p
           → (M s ⊗C Mon.R (M s) p) ⇒ Mon.R (N t) q)
        ((S ◃ M) ⇒ (T ◃ N))
TAC₂ S M T N =
  compIso (codomainIsoDep λ s → Σ-cong-iso-snd λ t → Σ-Π-Iso)
  (compIso Σ-Π-Iso
  (compIso (Σ-cong-iso-snd λ f → Σ-Π-Iso)
   record-iso))
  where
  record-iso : Iso _ ((S ◃ M) ⇒ (T ◃ N))
  fun record-iso (f , g , h) = record { S = f ; P = g ; R = h }
  inv record-iso m = _⇒_.S m , _⇒_.P m , _⇒_.R m
  rightInv record-iso m = refl
  leftInv record-iso x = refl

------------------------------------------------------------------------
-- The theorem, given the key lemma

module _ (key : KeyLemma) where

  representation : (H J : Cont₂) → Iso (Nat ⟦ H ⟧c ⟦ J ⟧c) (H ⇒ J)

  representationM : (Γ Θ : Mon)
    → Iso (Nat ⟦ Γ ⟧m ⟦ Θ ⟧m)
          ((q : ⟨ Mon.P Θ ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → (Γ ⊗C Mon.R Γ p) ⇒ Mon.R Θ q)

  representation (S ◃ M) (T ◃ N) =
    Nat ⟦ S ◃ M ⟧c ⟦ T ◃ N ⟧c
      Iso⟨ mapOutΣ S (λ s → ⟦ M s ⟧m) ⟦ T ◃ N ⟧c ⟩
    ((s : ⟨ S ⟩) → Nat ⟦ M s ⟧m ⟦ T ◃ N ⟧c)
      Iso⟨ codomainIsoDep (λ s →
             connected FUN-terminal ⟦ M s ⟧m (connectedMon (M s)) T (λ t → ⟦ N t ⟧m)) ⟩
    ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t → Nat ⟦ M s ⟧m ⟦ N t ⟧m)
      Iso⟨ codomainIsoDep (λ s → Σ-cong-iso-snd λ t → representationM (M s) (N t)) ⟩
    ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t → (q : ⟨ Mon.P (N t) ⟩) → Σ ⟨ Mon.P (M s) ⟩ λ p
       → (M s ⊗C Mon.R (M s) p) ⇒ Mon.R (N t) q)
      Iso⟨ TAC₂ S M T N ⟩
    ((S ◃ M) ⇒ (T ◃ N)) ∎Iso

  representationM Γ (mon Q L) =
    Nat ⟦ Γ ⟧m ⟦ mon Q L ⟧m
      Iso⟨ natΠ ⟦ Γ ⟧m Q (λ q → appF ⟦ L q ⟧c) ⟩
    ((q : ⟨ Q ⟩) → Nat ⟦ Γ ⟧m (appF ⟦ L q ⟧c))
      Iso⟨ codomainIsoDep (λ q → key Γ ⟦ L q ⟧c) ⟩
    ((q : ⟨ Q ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → (s : ⟨ Cont₂.S (Mon.R Γ p) ⟩)
       → Nat ⟦ Γ ⊗ Cont₂.M (Mon.R Γ p) s ⟧m ⟦ L q ⟧c)
      Iso⟨ codomainIsoDep (λ q → Σ-cong-iso-snd λ p →
             invIso (mapOutΣ (Cont₂.S (Mon.R Γ p))
                             (λ s → ⟦ Γ ⊗ Cont₂.M (Mon.R Γ p) s ⟧m) ⟦ L q ⟧c)) ⟩
    ((q : ⟨ Q ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → Nat ⟦ Γ ⊗C Mon.R Γ p ⟧c ⟦ L q ⟧c)
      Iso⟨ codomainIsoDep (λ q → Σ-cong-iso-snd λ p →
             representation (Γ ⊗C Mon.R Γ p) (L q)) ⟩
    ((q : ⟨ Q ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → (Γ ⊗C Mon.R Γ p) ⇒ L q) ∎Iso
