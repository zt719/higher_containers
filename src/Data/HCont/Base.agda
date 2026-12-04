{-# OPTIONS --cubical #-}

module Data.HCont.Base where

open import Agda.Primitive using (lzero; lsuc)
open import Prelude

{- Tys & Contexts & Variables -}

infixr 20 _⇒_
data Ty : Type where
  * : Ty
  _⇒_ : Ty → Ty → Ty

variable A B C : Ty

infixl 5 _▹_
data Con : Type where
  •   : Con
  _▹_ : Con → Ty → Con

variable Γ Δ Θ : Con

data Var : Con → Ty → Type where
  vz : Var (Γ ▹ A) A
  vs : Var Γ A → Var (Γ ▹ B) A

variable x y : Var Γ A

{- Normal Forms -}

infixr 4 _,_

-- A neutral term is a family of monomials indexed by shapes; a monomial
-- gives, for every variable, its positions and the spine applied to it
-- at each position.

mutual
  data Nf : Con → Ty → Type₁ where
    lam : Nf (Γ ▹ A) B → Nf Γ (A ⇒ B)
    ne  : Ne Γ * → Nf Γ *

  record Ne (Γ : Con) (B : Ty) : Type₁ where
    inductive
    constructor _◃_
    field
      S : Type
      M : S → Mon Γ B

  record Mon (Γ : Con) (B : Ty) : Type₁ where
    inductive
    eta-equality
    constructor _+_
    field
      P : Var Γ A → Type
      R : (x : Var Γ A) → P x → Sp Γ A B

  data Sp : Con → Ty → Ty → Type₁ where
    ε   : Sp Γ A A
    _,_ : Nf Γ A → Sp Γ B C → Sp Γ (A ⇒ B) C

variable t u w : Nf Γ A
variable spr tql : Ne Γ A
variable ts us ws : Sp Γ A B

-- The previous presentation, with positions and spines indexed by shapes

mkNe : (S : Type) (P : {A : Ty} → Var Γ A → S → Type)
       (R : {A : Ty} (x : Var Γ A) (s : S) → P x s → Sp Γ A B) → Ne Γ B
mkNe S P R = S ◃ λ s → (λ x → P x s) + (λ x p → R x s p)

NeP : (n : Ne Γ B) → Var Γ A → Ne.S n → Type
NeP n x s = Mon.P (Ne.M n s) x

NeR : (n : Ne Γ B) (x : Var Γ A) (s : Ne.S n) → NeP n x s → Sp Γ A B
NeR n x s = Mon.R (Ne.M n s) x

HCont : Ty → Type₁
HCont = Nf •

ap : Nf Γ (A ⇒ B) → Nf (Γ ▹ A) B
ap (lam t) = t

en : Nf Γ * → Ne Γ *
en (ne spr) = spr

{- Variable Weakening & (Heterogeneous) Equality -}

_-_ : (Γ : Con) → Var Γ A → Con
• - ()
(Γ ▹ A) - vz = Γ
(Γ ▹ A) - (vs x) = (Γ - x) ▹ A

wkv : (x : Var Γ A) → Var (Γ - x) B → Var Γ B
wkv vz y = vs y
wkv (vs x) vz = vz
wkv (vs x) (vs y) = vs (wkv x y)

data EqVar : Var Γ A → Var Γ B → Type where
  same : EqVar x x
  diff : (x : Var Γ A) (y : Var (Γ - x) B) → EqVar x (wkv x y)

eq : (x : Var Γ A) (y : Var Γ B) → EqVar x y
eq vz vz = same
eq vz (vs y) = diff vz y
eq (vs x) vz = diff (vs x) vz
eq (vs x) (vs y) with eq x y
eq (vs x) (vs .x)          | same = same
eq (vs x) (vs .(wkv x y′)) | diff .x y′ = diff (vs x) (vs y′)

{- Normal Forms Weakening -}

-- The positions of a weakened monomial: none for x, and those of y for
-- wkv x y. Defined by recursion on x, so that the proofs can follow it.

wkP : (x : Var Γ A) → ({D : Ty} → Var (Γ - x) D → Type) → Var Γ C → Type
wkP vz P vz = ⊥
wkP vz P (vs y) = P y
wkP (vs x) P vz = P vz
wkP (vs x) P (vs z) = wkP x (λ y → P (vs y)) z

wkR : (x : Var Γ A) (P : {D : Ty} → Var (Γ - x) D → Type) {X : Ty → Type₁}
    → ({D : Ty} (y : Var (Γ - x) D) → P y → X D)
    → (z : Var Γ C) → wkP x P z → X C
wkR vz P g vz ()
wkR vz P g (vs y) p = g y p
wkR (vs x) P g vz p = g vz p
wkR (vs x) P g (vs z) p = wkR x (λ y → P (vs y)) (λ y → g (vs y)) z p

wkNf : (x : Var Γ A) → Nf (Γ - x) B → Nf Γ B

wkNe : (x : Var Γ A) → Ne (Γ - x) B → Ne Γ B

wkMon : (x : Var Γ A) → Mon (Γ - x) B → Mon Γ B

wkSp : (x : Var Γ A) → Sp (Γ - x) B C → Sp Γ B C

wkNf x (lam t) = lam (wkNf (vs x) t)
wkNf x (ne spr) = ne (wkNe x spr)

wkNe x (S ◃ M) = S ◃ λ s → wkMon x (M s)

wkMon x (P + R) = wkP x P + wkR x P (λ y p → wkSp x (R y p))

wkSp x ε = ε
wkSp x (t , ts) = wkNf x t , wkSp x ts

{- η-expansion -}

appSp : Sp Γ A (B ⇒ C) → Nf Γ B → Sp Γ A C
appSp ε u = u , ε
appSp (t , ts) u = t , appSp ts u

nvar : Var Γ A → Nf Γ A

ne2nf : Ne Γ A → Nf Γ A

-- The neutral term with its last argument abstracted as the new variable vz
shiftNe : Ne Γ (A ⇒ C) → Ne (Γ ▹ A) C

-- A variable occurs exactly once, applied to the empty spine. Defined by
-- recursion on the two variables, so that the proofs can follow it.

varP : Var Γ A → Var Γ C → Type
varP vz vz = ⊤
varP vz (vs y) = ⊥
varP (vs x) vz = ⊥
varP (vs x) (vs y) = varP x y

varR : (x : Var Γ A) (y : Var Γ C) → varP x y → Sp Γ C A
varR vz vz tt = ε
varR (vs x) (vs y) p = wkSp vz (varR x y p)

nvar x = ne2nf (mkNe ⊤ (λ y _ → varP x y) (λ y _ p → varR x y p))

ne2nf {Γ} {*} spr = ne spr
ne2nf {Γ} {A ⇒ C} n = lam (ne2nf (shiftNe n))

shiftNe {Γ} {A} {C} n = mkNe S P′ R′
  where
  S = Ne.S n
  P : {D : Ty} → Var Γ D → S → Type
  P = NeP n
  R : {D : Ty} (y : Var Γ D) (s : S) → P y s → Sp Γ D _
  R = NeR n

  P′ : Var (Γ ▹ A) B → S → Type
  P′ vz s = ⊥
  P′ (vs x) s = P x s

  R′ : (x : Var (Γ ▹ A) B) (s : S) → P′ x s → Sp (Γ ▹ A) B C
  R′ vz s ()
  R′ (vs x) s p = appSp (wkSp vz (R x s p)) (nvar vz)

{- Normalization -}

_[_:=_] : Nf Γ B → (x : Var Γ A) → Nf (Γ - x) A → Nf (Γ - x) B

_<_:=_> : Sp Γ B C → (x : Var Γ A) → Nf (Γ - x) A → Sp (Γ - x) B C

napp : Nf Γ (A ⇒ B) → Nf Γ A → Nf Γ B

_◇_ : Nf Γ A → Sp Γ A B → Nf Γ B

-- Substituting into the spine at a position of a monomial
subᵐ : (m : Mon Γ C) {D : Ty} (y : Var Γ D) → Mon.P m y
     → (x : Var Γ A) → Nf (Γ - x) A → Sp (Γ - x) D C

lam t [ x := u ] = lam (t [ vs x := wkNf vz u ])
_[_:=_] {Γ} (ne (S ◃ M)) x u = ne (mkNe S′ P′ R′)
  where
  P : {D : Ty} → Var Γ D → S → Type
  P y s = Mon.P (M s) y
  R : {D : Ty} (y : Var Γ D) (s : S) → P y s → Sp Γ D *
  R y s p = Mon.R (M s) y p

  -- each occurrence of x is replaced by u applied to its spine
  arg : (s : S) → P x s → Ne (Γ - x) *
  arg s p = en (u ◇ subᵐ (M s) x p x u)

  S′ : Type
  S′ = Σ[ s ∈ S ] ((p : P x s) → Ne.S (arg s p))

  P′ : Var (Γ - x) C → S′ → Type
  P′ y (s , f) = P (wkv x y) s ⊎ (Σ[ p ∈ P x s ] NeP (arg s p) y (f p))

  R′ : (y : Var (Γ - x) C) (s : S′) → P′ y s → Sp (Γ - x) C *
  R′ y (s , f) (inj₁ p) = subᵐ (M s) (wkv x y) p x u
  R′ y (s , f) (inj₂ (p , q)) = NeR (arg s p) y (f p) q

subᵐ (P + R) y p x u = R y p < x := u >

ε < x := u > = ε
(t , ts) < x := u > = (t [ x := u ]) , (ts < x := u >)

napp (lam t) u = t [ vz := u ]

t ◇ ε = t
t ◇ (u , us) = napp t u ◇ us

{- Algebraic Structures -}

⊤nf : Nf Γ A
⊤nf {Γ} {*} = ne (⊤ ◃ λ _ → (λ _ → ⊥) + λ _ ())
⊤nf {Γ} {A ⇒ B} = lam ⊤nf

⊥nf : Nf Γ A
⊥nf {Γ} {*} = ne (⊥ ◃ λ ())
⊥nf {Γ} {A ⇒ B} = lam ⊥nf

_×nf_ : Nf Γ A → Nf Γ A → Nf Γ A
lam t ×nf lam u = lam (t ×nf u)
_×nf_ {Γ} {B} (ne n) (ne k) = ne (mkNe S′ P′ R′)
  where
  S = Ne.S n
  P : {D : Ty} → Var Γ D → S → Type
  P = NeP n
  R : {D : Ty} (y : Var Γ D) (s : S) → P y s → Sp Γ D _
  R = NeR n
  T = Ne.S k
  Q : {D : Ty} → Var Γ D → T → Type
  Q = NeP k
  L : {D : Ty} (y : Var Γ D) (s : T) → Q y s → Sp Γ D _
  L = NeR k

  S′ : Type
  S′ = S × T

  P′ : Var Γ A → S′ → Type
  P′ x (s , t) = P x s ⊎ Q x t

  R′ : (x : Var Γ A) (s : S′) → P′ x s → Sp Γ A B
  R′ x (s , t) (inj₁ p) = R x s p
  R′ x (s , t) (inj₂ q) = L x t q

_⊎nf_ : Nf Γ A → Nf Γ A → Nf Γ A
lam t ⊎nf lam u = lam (t ⊎nf u)
_⊎nf_ {Γ} {B} (ne n) (ne k) = ne (mkNe S′ P′ R′)
  where
  S = Ne.S n
  P : {D : Ty} → Var Γ D → S → Type
  P = NeP n
  R : {D : Ty} (y : Var Γ D) (s : S) → P y s → Sp Γ D _
  R = NeR n
  T = Ne.S k
  Q : {D : Ty} → Var Γ D → T → Type
  Q = NeP k
  L : {D : Ty} (y : Var Γ D) (s : T) → Q y s → Sp Γ D _
  L = NeR k

  S′ : Type
  S′ = S ⊎ T

  P′ : Var Γ A → S′ → Type
  P′ x (inj₁ s) = P x s
  P′ x (inj₂ t) = Q x t

  R′ : (x : Var Γ A) (s : S′) → P′ x s → Sp Γ A B
  R′ x (inj₁ s) p = R x s p
  R′ x (inj₂ t) q = L x t q

Πnf : (I : Type) → (I → Nf Γ A) → Nf Γ A
Πnf {Γ} {A ⇒ B} I ts = lam (Πnf I (λ i → ap (ts i)))
Πnf {Γ} {*} I ts = ne (mkNe S P R)
  where
  S : Type
  S = (i : I) → en (ts i) .Ne.S

  P : Var Γ A → S → Type
  P x f = Σ[ i ∈ I ] NeP (en (ts i)) x (f i)

  R : (x : Var Γ A) (s : S) → P x s → Sp Γ A *
  R x f (i , p) = NeR (en (ts i)) x (f i) p

Σnf : (I : Type) → (I → Nf Γ A) → Nf Γ A
Σnf {Γ} {A ⇒ B} I ts = lam (Σnf I (λ i → ap (ts i)))
Σnf {Γ} {*} I ts = ne (mkNe S P R)
  where
  S : Type
  S = Σ[ i ∈ I ] en (ts i) .Ne.S

  P : Var Γ A → S → Type
  P x (i , s) = NeP (en (ts i)) x s

  R : (x : Var Γ A) (s : S) → P x s → Sp Γ A *
  R x (i , s) p = NeR (en (ts i)) x s p

infix 2 Σnf-syntax
Σnf-syntax : (I : Type) → (I → Nf Γ A) → Nf Γ A
Σnf-syntax = Πnf
syntax Σnf-syntax A (λ x → B) = Σnf[ x ∈ A ] B

infix 2 Πnf-syntax
Πnf-syntax : (I : Type) → (I → Nf Γ A) → Nf Γ A
Πnf-syntax = Πnf
syntax Πnf-syntax A (λ x → B) = Πnf[ x ∈ A ] B

{- Type Interpretation -}

⟦_⟧k : Ty → Type₁
⟦ * ⟧k = Type
⟦ A ⇒ B ⟧k = ⟦ A ⟧k → ⟦ B ⟧k

⟦_⟧c : Con → Type₁
⟦ • ⟧c = Lift (lsuc lzero) ⊤
⟦ Γ ▹ A ⟧c = ⟦ Γ ⟧c × ⟦ A ⟧k

⟦_⟧v : Var Γ A → ⟦ Γ ⟧c → ⟦ A ⟧k
⟦ vz ⟧v (as , a) = a
⟦ vs x ⟧v (as , a) = ⟦ x ⟧v as

⟦_⟧nf : Nf Γ A → ⟦ Γ ⟧c → ⟦ A ⟧k

⟦_⟧ne : Ne Γ * → ⟦ Γ ⟧c → Type

⟦_⟧sp : Sp Γ A B → ⟦ Γ ⟧c → ⟦ A ⟧k → ⟦ B ⟧k

⟦ lam t ⟧nf as a = ⟦ t ⟧nf (as , a)
⟦ ne spr ⟧nf as = ⟦ spr ⟧ne as

⟦_⟧ne {Γ} (S ◃ M) as =
  Σ[ s ∈ S ] ({A : Ty} (x : Var Γ A) (p : Mon.P (M s) x)
  → ⟦ Mon.R (M s) x p ⟧sp as (⟦ x ⟧v as))

⟦ ε ⟧sp as a = a
⟦ t , ts ⟧sp as f = ⟦ ts ⟧sp as (f (⟦ t ⟧nf as))

⟦_⟧ : HCont A → ⟦ A ⟧k
⟦ x ⟧ = ⟦ x ⟧nf (lift tt)

{- Λ Terms -}

data Tm : Con → Ty → Type₁ where
  var : Var Γ A → Tm Γ A
  lam : Tm (Γ ▹ A) B → Tm Γ (A ⇒ B)
  app : Tm Γ (A ⇒ B) → Tm Γ A → Tm Γ B
  Πᶜ : (I : Type) → (I → Tm Γ A) → Tm Γ A
  Σᶜ : (I : Type) → (I → Tm Γ A) → Tm Γ A

{- Normalization -}

nf : Tm Γ A → Nf Γ A
nf (var x) = nvar x
nf (lam t) = lam (nf t)
nf (app t u) = napp (nf t) (nf u)
nf (Πᶜ I f) = Πnf I (nf ∘ f)
nf (Σᶜ I f) = Σnf I (nf ∘ f)

{- Embedding -}

emb : Nf Γ A → Tm Γ A

embSp : Sp Γ A B → Tm Γ A → Tm Γ B

emb (lam t) = lam (emb t)
emb {Γ} {A} (ne (S ◃ M))
  = Σᶜ S (λ s → Πᶜ (Var Γ A) (λ x → Πᶜ (Mon.P (M s) x) (λ p → embSp (Mon.R (M s) x p) (var x))))

embSp ε u = u
embSp (t , ts) u = embSp ts (app u (emb t))
