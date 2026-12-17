{-# OPTIONS --cubical #-}

-- The representation theorem for kind (∗→∗)→(∗→∗) (Theorem thm:fx of
-- the note):
--
--   ∫_{F,X} H (F , X) → J (F , X)  ≅  H ⇒ J
--
--   ∫ H → J
--   ≅ (s) → ∫ Γ_s → J                                     map out of Σ
--   ≅ (s) → Σ t. ∫ Γ_s → Θ_t                              Γ_s connected
--   ≅ (s) → Σ t. (o : Θ_t.PX ⊎ Θ_t.P) → ∫ Γ_s → Θ_t at o   ends commute with Π
--   ≅ (s) → Σ t. ((x : Θ_t.PX) → ∫ Γ_s → X)
--              × ((q : Θ_t.P) → ∫ Γ_s → F (Θ_t.R q))
--   ≅ (s) → Σ t. (Θ_t.PX → Γ_s.PX)                        X-lemma
--              × ((q) → Σ p. (s') → ∫ Γ_s ⊗ R_p.M s' → Θ_t.R q)
--                                                          key lemma
--   ≅ (s) → Σ t. (Θ_t.PX → Γ_s.PX) × ((q) → Σ p. Γ_s ⊗C R_p ⇒ Θ_t.R q)
--                                                          map out of Σ,
--                                                          induction
--   ≅ H ⇒ J                                                TAC

module TheoremFX where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (Π⊎Iso)
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Ends
open import Yoneda using (mapOutΣ)
open import Sums using (connected)
open import Cont2 using (natΠ)
open import Cont2FX
open import KeyLemmaFX using (xLemma ; keyLemma)

open Iso

-- TAC, together with reading the result as a record
TAC : (S : hSet ℓ-zero) (M : ⟨ S ⟩ → Mon) (T : hSet ℓ-zero) (N : ⟨ T ⟩ → Mon)
  → Iso ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t →
           ((x : ⟨ Mon.PX (N t) ⟩) → ⟨ Mon.PX (M s) ⟩)
         × ((q : ⟨ Mon.P (N t) ⟩) → Σ ⟨ Mon.P (M s) ⟩ λ p
              → (M s ⊗C Mon.R (M s) p) ⇒ Mon.R (N t) q))
        ((S ◃ M) ⇒ (T ◃ N))
fun (TAC S M T N) h = record
  { S = λ s → fst (h s)
  ; X = λ s → fst (snd (h s))
  ; P = λ s q → fst (snd (snd (h s)) q)
  ; R = λ s q → snd (snd (snd (h s)) q) }
inv (TAC S M T N) f s =
  _⇒_.S f s , _⇒_.X f s , λ q → _⇒_.P f s q , _⇒_.R f s q
rightInv (TAC S M T N) f = refl
leftInv (TAC S M T N) h = refl

representation : (H J : Cont) → Iso (Nat ⟦ H ⟧c ⟦ J ⟧c) (H ⇒ J)

representationM : (Γ Θ : Mon)
  → Iso (Nat ⟦ Γ ⟧m ⟦ Θ ⟧m)
        (((x : ⟨ Mon.PX Θ ⟩) → ⟨ Mon.PX Γ ⟩)
       × ((q : ⟨ Mon.P Θ ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → (Γ ⊗C Mon.R Γ p) ⇒ Mon.R Θ q))

representation (S ◃ M) (T ◃ N) =
  Nat ⟦ S ◃ M ⟧c ⟦ T ◃ N ⟧c
    Iso⟨ mapOutΣ S (λ s → ⟦ M s ⟧m) ⟦ T ◃ N ⟧c ⟩
  ((s : ⟨ S ⟩) → Nat ⟦ M s ⟧m ⟦ T ◃ N ⟧c)
    Iso⟨ codomainIsoDep (λ s →
           connected 𝔻-terminal ⟦ M s ⟧m (connectedMon (M s)) T (λ t → ⟦ N t ⟧m)) ⟩
  ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t → Nat ⟦ M s ⟧m ⟦ N t ⟧m)
    Iso⟨ codomainIsoDep (λ s → Σ-cong-iso-snd λ t → representationM (M s) (N t)) ⟩
  ((s : ⟨ S ⟩) → Σ ⟨ T ⟩ λ t →
       ((x : ⟨ Mon.PX (N t) ⟩) → ⟨ Mon.PX (M s) ⟩)
     × ((q : ⟨ Mon.P (N t) ⟩) → Σ ⟨ Mon.P (M s) ⟩ λ p
          → (M s ⊗C Mon.R (M s) p) ⇒ Mon.R (N t) q))
    Iso⟨ TAC S M T N ⟩
  ((S ◃ M) ⇒ (T ◃ N)) ∎Iso

representationM Γ (mon Q L QX) =
  Nat ⟦ Γ ⟧m ⟦ mon Q L QX ⟧m
    Iso⟨ natΠ ⟦ Γ ⟧m (Occ QX Q) (⊎.rec (λ _ → SndF) (λ q → appFX ⟦ L q ⟧c)) ⟩
  ((o : ⟨ QX ⟩ ⊎ ⟨ Q ⟩) → Nat ⟦ Γ ⟧m (⊎.rec (λ _ → SndF) (λ q → appFX ⟦ L q ⟧c) o))
    Iso⟨ Π⊎Iso ⟩
  (((x : ⟨ QX ⟩) → Nat ⟦ Γ ⟧m SndF) × ((q : ⟨ Q ⟩) → Nat ⟦ Γ ⟧m (appFX ⟦ L q ⟧c)))
    Iso⟨ prodIso (codomainIso (xLemma Γ))
                 (codomainIsoDep λ q →
                    compIso (keyLemma Γ ⟦ L q ⟧c)
                    (Σ-cong-iso-snd λ p →
                       compIso (invIso (mapOutΣ (Cont.S (Mon.R Γ p))
                                          (λ s → ⟦ Γ ⊗ Cont.M (Mon.R Γ p) s ⟧m) ⟦ L q ⟧c))
                               (representation (Γ ⊗C Mon.R Γ p) (L q)))) ⟩
  (((x : ⟨ QX ⟩) → ⟨ Mon.PX Γ ⟩)
   × ((q : ⟨ Q ⟩) → Σ ⟨ Mon.P Γ ⟩ λ p → (Γ ⊗C Mon.R Γ p) ⇒ L q)) ∎Iso
