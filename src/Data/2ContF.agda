{-# OPTIONS --cubical #-}

-- Second-order containers of kind (* → *) → *, as sums of monomials,
-- and their morphisms as derived via Yoneda.

module Data.2ContF where

open import Prelude

------------------------------------------------------------------------
-- Definition
--
--   M F = Π (p : P). F (R p F)          monomial
--   H F = Σ (s : S). M s F              container = sum of monomials

record 2Mon : Type₁
record 2Cont : Type₁

record 2Mon where
  pattern
  inductive
  constructor mon
  field
    P : Type
    R : P → 2Cont

record 2Cont where
  pattern
  inductive
  constructor _◃_
  field
    S : Type
    M : S → 2Mon

open 2Mon
open 2Cont

-- Product of monomials (context extension)

_⊗_ : 2Mon → 2Mon → 2Mon
mon P R ⊗ mon P' R' = mon (P ⊎ P') λ { (inl p) → R p ; (inr p') → R' p' }

------------------------------------------------------------------------
-- Interpretation

⟦_⟧M : 2Mon → (Type → Type) → Type
⟦_⟧C : 2Cont → (Type → Type) → Type

⟦ mon P R ⟧M F = (p : P) → F (⟦ R p ⟧C F)
⟦ S ◃ M ⟧C F = Σ[ s ∈ S ] ⟦ M s ⟧M F

pair⊗ : (Γ Δ : 2Mon) {F : Type → Type}
      → ⟦ Γ ⟧M F → ⟦ Δ ⟧M F → ⟦ Γ ⊗ Δ ⟧M F
pair⊗ (mon P R) (mon P' R') γ δ (inl p) = γ p
pair⊗ (mon P R) (mon P' R') γ δ (inr p') = δ p'

------------------------------------------------------------------------
-- Morphisms
--
-- First-order style (shapes forwards, F-positions backwards), plus a
-- recursive component: a morphism between the inner containers in the
-- context of the source monomial. That context is absorbed into the
-- source of the recursive call, using the product of a monomial with a
-- container (Γ ⊗C H ≅ Γ × H):
--
--   Nat (Σ s. M s , J) ≅ (S ◃ M) ⇒² J
--
-- by Yoneda, the Key Lemma, and the type-theoretic axiom of choice.

infixr 5 _⊗C_
_⊗C_ : 2Mon → 2Cont → 2Cont
Γ ⊗C (S ◃ M) = S ◃ λ s → Γ ⊗ M s

infixr 0 _⇒²_
_⇒²_ : 2Cont → 2Cont → Type
(S ◃ M) ⇒² (T ◃ N) =
  Σ[ fS ∈ (S → T) ]                                       -- shapes forwards
  Σ[ fP ∈ ((s : S) → P (N (fS s)) → P (M s)) ]            -- F-positions backwards
  ((s : S) (q : P (N (fS s))) →                           -- recursively, in context M s
    M s ⊗C R (M s) (fP s q) ⇒² R (N (fS s)) q)

------------------------------------------------------------------------
-- Action of morphisms on functors

module _ (F : Type → Type)
         (fmap : {A B : Type} → (A → B) → F A → F B) where

  fsM : (K : 2Mon) → ⟦ K ⟧M F → (p : P K) → F (⟦ R K p ⟧C F)
  fsM (mon _ _) k = k

  mkM : (K : 2Mon) → ((p : P K) → F (⟦ R K p ⟧C F)) → ⟦ K ⟧M F
  mkM (mon _ _) k = k

  pair⊗C : (Γ : 2Mon) (H : 2Cont) → ⟦ Γ ⟧M F → ⟦ H ⟧C F → ⟦ Γ ⊗C H ⟧C F
  pair⊗C Γ (S ◃ M) γ (s , m) = s , pair⊗ Γ (M s) γ m

  app : (H J : 2Cont) → H ⇒² J → ⟦ H ⟧C F → ⟦ J ⟧C F
  app (S ◃ M) (T ◃ N) (fS , fP , fR) (s , m) =
    fS s ,
    mkM (N (fS s)) λ q →
      fmap (λ h → app (M s ⊗C R (M s) (fP s q)) (R (N (fS s)) q) (fR s q)
                      (pair⊗C (M s) (R (M s) (fP s q)) m h))
           (fsM (M s) m (fP s q))

  ⟦_⟧⇒ : {H J : 2Cont} → H ⇒² J → ⟦ H ⟧C F → ⟦ J ⟧C F
  ⟦_⟧⇒ {H} {J} = app H J
