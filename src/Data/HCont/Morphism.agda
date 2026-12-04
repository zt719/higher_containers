{-# OPTIONS --cubical #-}

module Data.HCont.Morphism where

open import Prelude
open import Data.HCont.Base

------------------------------------------------------------------------
-- Gluing a monomial
--
-- The product of two monomials sums the positions of every variable.
-- Gluing a monomial onto a neutral multiplies it into the monomial at
-- every shape; onto a normal form, it is weakened under λ; onto a
-- spine, it is glued onto every argument.

infixr 5 _·_ _⋉Ne_ _⋉Nf_ _⋉Sp_
_·_ : Mon Γ B → Mon Γ B → Mon Γ B
m · n = record
  { P = λ x → Mon.P m x ⊎ Mon.P n x
  ; R = λ x → λ { (inj₁ p) → Mon.R m x p ; (inj₂ q) → Mon.R n x q } }

_⋉Ne_ : Mon Γ B → Ne Γ B → Ne Γ B
m ⋉Ne (S ◃ M) = S ◃ λ s → m · M s

_⋉Nf_ : Mon Γ * → Nf Γ A → Nf Γ A
_⋉Sp_ : Mon Γ * → Sp Γ A B → Sp Γ A B

m ⋉Nf lam t = lam (wkMon vz m ⋉Nf t)
m ⋉Nf ne n = ne (m ⋉Ne n)

m ⋉Sp ε = ε
m ⋉Sp (t , ts) = (m ⋉Nf t) , (m ⋉Sp ts)

------------------------------------------------------------------------
-- Morphisms
--
-- Between λ-abstractions: a morphism of the bodies. Between neutrals:
-- shapes forwards, positions of every variable backwards, and for every
-- target position a morphism of spines, whose source is the source
-- spine glued with the whole source monomial M s. Between spines:
-- argument-wise.

data NfHom : Nf Γ A → Nf Γ A → Type₁
record NeHom (H J : Ne Γ *) : Type₁
data SpHom : Sp Γ A B → Sp Γ A B → Type₁

data NfHom where
  lam : {t u : Nf (Γ ▹ A) B} → NfHom t u → NfHom (lam t) (lam u)
  ne  : {H J : Ne Γ *} → NeHom H J → NfHom (ne H) (ne J)

record NeHom {Γ} H J where
  constructor _◃_◃_
  inductive
  open Ne H
  open Ne J renaming (S to T ; M to N)
  open Mon
  field
    fS : S → T
    fP : (s : S) (x : Var Γ A) → P (N (fS s)) x → P (M s) x
    fR : (s : S) (x : Var Γ A) (q : P (N (fS s)) x)
       → SpHom (M s ⋉Sp R (M s) x (fP s x q)) (R (N (fS s)) x q)

data SpHom where
  ε   : SpHom {Γ} {A} ε ε
  _,_ : {t u : Nf Γ A} {ts us : Sp Γ B C}
      → NfHom t u → SpHom ts us → SpHom (t , ts) (u , us)

HContHom : HCont A → HCont A → Type₁
HContHom = NfHom

------------------------------------------------------------------------
-- Projections: forgetting the glued monomial

πNf : (m : Mon Γ *) (t : Nf Γ A) → NfHom (m ⋉Nf t) t
πSp : (m : Mon Γ *) (ts : Sp Γ A B) → SpHom (m ⋉Sp ts) ts

πNf m (lam t) = lam (πNf (wkMon vz m) t)
πNf m (ne (S ◃ M)) =
  ne ( id
     ◃ (λ s x q → inj₂ q)
     ◃ λ s x q → πSp (m · M s) (Mon.R (M s) x q))

πSp m ε = ε
πSp m (t , ts) = πNf m t , πSp m ts

------------------------------------------------------------------------
-- Identity
--
-- Shapes and positions are mapped identically; each recursive
-- component forgets the glued monomial.

idNf : (t : Nf Γ A) → NfHom t t
idNf (lam t) = lam (idNf t)
idNf (ne (S ◃ M)) =
  ne (id ◃ (λ s x q → q) ◃ λ s x q → πSp (M s) (Mon.R (M s) x q))

idHCont : (H : HCont A) → HContHom H H
idHCont = idNf
