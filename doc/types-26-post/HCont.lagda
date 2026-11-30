\begin{code}
{-# OPTIONS --cubical -WnoUnsupportedIndexedMatch #-}

open import Prelude

{- Tys & Contexts & Variables -}

infixr 20 _⇒_
data Kind : Type where
  * : Kind
  _⇒_ : Kind → Kind → Kind

variable A B C : Kind

infixl 5 _▹_
data ConK : Type where
  •   : ConK
  _▹_ : ConK → Kind → ConK

variable Γ Δ Θ : ConK

data Var : ConK → Kind → Type where
  vz : Var (Γ ▹ A) A
  vs : Var Γ A → Var (Γ ▹ B) A

variable x y : Var Γ A

{- Normal Forms -}

infixr 4 _,_

data Nf : ConK → Kind → Type₁

record Ne (Γ : ConK) (B : Kind) : Type₁

data Sp : ConK → Kind → Kind → Type₁

data Nf where
  lam : Nf (Γ ▹ A) B → Nf Γ (A ⇒ B)
  ne  : Ne Γ * → Nf Γ *

variable t u w : Nf Γ A

record Ne Γ B where
  constructor _◃_◃_
  inductive
  field
    S : Type
    P : Var Γ A → S → Type
    R : (x : Var Γ A) (s : S) → P x s → Sp Γ A B

variable spr tql : Ne Γ A

data Sp where
  ε   : Sp Γ A A
  _,_ : Nf Γ A → Sp Γ B C → Sp Γ (A ⇒ B) C
  
variable ts us ws : Sp Γ A B

HCont : Kind → Type₁
HCont = Nf •

ap : Nf Γ (A ⇒ B) → Nf (Γ ▹ A) B
ap (lam t) = t

en : Nf Γ * → Ne Γ *
en (ne spr) = spr

{- Variable Weakening & (Heterogeneous) Equality -}

_-_ : (Γ : ConK) → Var Γ A → ConK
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

wkNf : (x : Var Γ A) → Nf (Γ - x) B → Nf Γ B

wkNe : (x : Var Γ A) → Ne (Γ - x) B → Ne Γ B

wkSp : (x : Var Γ A) → Sp (Γ - x) B C → Sp Γ B C

wkNf x (lam t) = lam (wkNf (vs x) t)
wkNf x (ne spr) = ne (wkNe x spr)

wkNe {Γ} {A} {C} x (S ◃ P ◃ R) = S′ ◃ P′ ◃ R′
  where
  S′ : Type
  S′ = S
  
  P′ : Var Γ B → S → Type
  P′ y  s with eq x y
  P′ .x s | same = ⊥
  P′ y  s | diff .x y′ = P y′ s

  R′ : (y : Var Γ B) (s : S) → P′ y s → Sp Γ B C
  R′ y s p with eq x y
  R′ y s p | diff .x y′ = wkSp x (R y′ s p)

wkSp x ε = ε
wkSp x (t , ts) = wkNf x t , wkSp x ts

{- η-expansion -}

appSp : Sp Γ A (B ⇒ C) → Nf Γ B → Sp Γ A C
appSp ε u = u , ε
appSp (t , ts) u = t , appSp ts u

nvar : Var Γ A → Nf Γ A

ne2nf : Ne Γ A → Nf Γ A

nvar {Γ} {B} x = ne2nf (S ◃ P ◃ R)
  where
  S : Type
  S = ⊤

  P : Var Γ A → S → Type
  P y  tt with eq x y
  P .x tt | same = ⊤
  P y  tt | diff .x y′ = ⊥

  R : (y : Var Γ A) (s : S) → P y s → Sp Γ A B
  R y tt p with eq x y
  R .x tt p | same = ε
  R y tt () | diff .x y′

ne2nf {Γ} {*} spr = ne spr
ne2nf {Γ} {A ⇒ C} (S ◃ P ◃ R) = lam (ne2nf (S ◃ P′ ◃ R′))
  where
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

lam t [ x := u ] = lam (t [ vs x := wkNf vz u ])
ne {Γ} (S ◃ P ◃ R) [ x := u ] = ne (S′ ◃ P′ ◃ R′)
  where
  -- every occurrence of x (a position p : P x s) becomes u applied to
  -- its (substituted) spine, which is again a neutral container
  U : (s : S) → P x s → Ne (Γ - x) *
  U s p = en (u ◇ (R x s p < x := u >))

  -- a shape: an old shape, and a shape of U at every occurrence of x
  S′ : Type
  S′ = Σ[ s ∈ S ] ((p : P x s) → U s p .Ne.S)

  -- positions of y: its old positions, or its positions inside some U
  P′ : Var (Γ - x) B → S′ → Type
  P′ y (s , f) = P (wkv x y) s ⊎ Σ[ p ∈ P x s ] U s p .Ne.P y (f p)

  R′ : (y : Var (Γ - x) B) (s : S′) → P′ y s → Sp (Γ - x) B *
  R′ y (s , f) (inj₁ p)       = R (wkv x y) s p < x := u >
  R′ y (s , f) (inj₂ (p , q)) = U s p .Ne.R y (f p) q

ε < x := u > = ε
(t , ts) < x := u > = (t [ x := u ]) , (ts < x := u >)

napp (lam t) u = t [ vz := u ]

t ◇ ε = t
t ◇ (u , us) = napp t u ◇ us

{-
{- Morphisms -}

data NfHom : (Γ : ConK) → Nf Γ A → Nf Γ A → Type₁

record NeHom Γ {B} (spr tql : Ne Γ B) : Type₁

data SpHom : (Γ : ConK) → Sp Γ A B → Sp Γ A B → Type₁

data NfHom where
  lam : NfHom (Γ ▹ A) t u → NfHom Γ (lam t) (lam u)
  ne  : NeHom Γ spr tql → NfHom Γ (ne spr) (ne tql)

record NeHom Γ {B} spr tql where
  constructor _◃_◃_
  inductive
  open Ne spr
  open Ne tql renaming (S to T; P to Q; R to L)
  field
    f : S → T
    g : (x : Var Γ A) (s : S) → Q x (f s) → P x s
    h : (x : Var Γ A) (s : S) (q : Q x (f s))
      → SpHom Γ (R x s (g x s q)) (L x (f s) q)
       
data SpHom where
  ε   : SpHom Γ (ε {A = A}) ε
  _,_ : NfHom Γ t u → SpHom Γ ts us → SpHom Γ (t , ts) (u , us)

HContHom : HCont A → HCont A → Type₁
HContHom = NfHom •

{- HCont A forms a category -}

private variable vwx : Ne Γ A

-- identity and composition (on Ne by projections, so that they also
-- compute on neutral morphisms)

idNf : (t : Nf Γ A) → NfHom Γ t t
idNe : (spr : Ne Γ B) → NeHom Γ spr spr
idSp : (ts : Sp Γ A B) → SpHom Γ ts ts

idNf (lam t)  = lam (idNf t)
idNf (ne spr) = ne (idNe spr)

idNe spr = (λ s → s) ◃ (λ x s p → p) ◃ λ x s p → idSp (Ne.R spr x s p)

idSp ε        = ε
idSp (t , ts) = idNf t , idSp ts

infixr 9 _∘nf_ _∘ne_ _∘sp_

_∘nf_ : NfHom Γ u w → NfHom Γ t u → NfHom Γ t w
_∘ne_ : NeHom Γ tql vwx → NeHom Γ spr tql → NeHom Γ spr vwx
_∘sp_ : SpHom Γ us ws → SpHom Γ ts us → SpHom Γ ts ws

lam m ∘nf lam n = lam (m ∘nf n)
ne m  ∘nf ne n  = ne (m ∘ne n)

-- shapes forward, positions backward, spines pointwise
n ∘ne m =
  (λ s → f n (f m s)) ◃ (λ x s q → g m x s (g n x (f m s) q))
  ◃ λ x s q → h n x (f m s) q ∘sp h m x s (g n x (f m s) q)
  where open NeHom

ε        ∘sp ε        = ε
(m , ms) ∘sp (n , ns) = (m ∘nf n) , (ms ∘sp ns)

-- laws: shapes and positions agree definitionally, spines by induction

idlNf : (m : NfHom Γ t u) → idNf u ∘nf m ≡ m
idlNe : (m : NeHom Γ spr tql) → idNe tql ∘ne m ≡ m
idlSp : (m : SpHom Γ ts us) → idSp us ∘sp m ≡ m

idlNf (lam m) i = lam (idlNf m i)
idlNf (ne m)  i = ne (idlNe m i)
idlNe (f ◃ g ◃ h) i = f ◃ g ◃ λ x s q → idlSp (h x s q) i
idlSp ε        i = ε
idlSp (m , ms) i = idlNf m i , idlSp ms i

idrNf : (m : NfHom Γ t u) → m ∘nf idNf t ≡ m
idrNe : (m : NeHom Γ spr tql) → m ∘ne idNe spr ≡ m
idrSp : (m : SpHom Γ ts us) → m ∘sp idSp ts ≡ m

idrNf (lam m) i = lam (idrNf m i)
idrNf (ne m)  i = ne (idrNe m i)
idrNe (f ◃ g ◃ h) i = f ◃ g ◃ λ x s q → idrSp (h x s q) i
idrSp ε        i = ε
idrSp (m , ms) i = idrNf m i , idrSp ms i

assocNf : {t′ : Nf Γ A} (o : NfHom Γ u w) (n : NfHom Γ t u) (m : NfHom Γ t′ t)
        → (o ∘nf n) ∘nf m ≡ o ∘nf (n ∘nf m)
assocNe : {spr tql vwx uvw : Ne Γ B} (o : NeHom Γ tql vwx) (n : NeHom Γ spr tql) (m : NeHom Γ uvw spr)
        → (o ∘ne n) ∘ne m ≡ o ∘ne (n ∘ne m)
assocSp : {ts′ : Sp Γ A B} (o : SpHom Γ us ws) (n : SpHom Γ ts us) (m : SpHom Γ ts′ ts)
        → (o ∘sp n) ∘sp m ≡ o ∘sp (n ∘sp m)

assocNf (lam o) (lam n) (lam m) i = lam (assocNf o n m i)
assocNf (ne o)  (ne n)  (ne m)  i = ne (assocNe o n m i)
assocNe (f'' ◃ g'' ◃ h'') (f' ◃ g' ◃ h') (f ◃ g ◃ h) i =
  (λ s → f'' (f' (f s))) ◃ (λ x s q → g x s (g' x (f s) (g'' x (f' (f s)) q))) ◃ λ x s q →
    assocSp (h'' x (f' (f s)) q) (h' x (f s) (g'' x (f' (f s)) q))
            (h x s (g' x (f s) (g'' x (f' (f s)) q))) i
assocSp ε        ε        ε        i = ε
assocSp (o , os) (n , ns) (m , ms) i = assocNf o n m i , assocSp os ns ms i

record Category : Type₂ where
  field
    Ob    : Type₁
    Hom   : Ob → Ob → Type₁
    idC   : (a : Ob) → Hom a a
    _∘C_  : {a b c : Ob} → Hom b c → Hom a b → Hom a c
    idl   : {a b : Ob} (m : Hom a b) → idC b ∘C m ≡ m
    idr   : {a b : Ob} (m : Hom a b) → m ∘C idC a ≡ m
    assoc : {a b c d : Ob} (o : Hom c d) (n : Hom b c) (m : Hom a b)
          → (o ∘C n) ∘C m ≡ o ∘C (n ∘C m)

HContCat : Kind → Category
HContCat A = record
  { Ob = HCont A ; Hom = HContHom ; idC = idNf ; _∘C_ = _∘nf_
  ; idl = idlNf ; idr = idrNf ; assoc = assocNf }

-- NeHoms with the same shape map are equal if their position and spine
-- maps agree pointwise; pairing them up lets the spine's type follow g
module _ {Γ B} {spr tql : Ne Γ B} where
  open Ne spr
  open Ne tql renaming (S to T; P to Q; R to L)

  NeHom≡ : {f : S → T} {g g' : {A : Kind} (x : Var Γ A) (s : S) → Q x (f s) → P x s}
    → {h  : {A : Kind} (x : Var Γ A) (s : S) (q : Q x (f s)) → SpHom Γ (R x s (g  x s q)) (L x (f s) q)}
    → {h' : {A : Kind} (x : Var Γ A) (s : S) (q : Q x (f s)) → SpHom Γ (R x s (g' x s q)) (L x (f s) q)}
    → ({A : Kind} (x : Var Γ A) (s : S) (q : Q x (f s))
       → _≡_ {A = Σ[ p ∈ P x s ] SpHom Γ (R x s p) (L x (f s) q)} (g x s q , h x s q) (g' x s q , h' x s q))
    → _≡_ {A = NeHom Γ spr tql} (f ◃ g ◃ h) (f ◃ g' ◃ h')
  NeHom≡ {f = f} e i = f ◃ (λ x s q → proj₁ (e x s q i)) ◃ (λ x s q → proj₂ (e x s q i))

{- napp H is a functor -}

-- weakening of morphisms

wkNfH : (x : Var Γ A) {t t' : Nf (Γ - x) B} → NfHom (Γ - x) t t' → NfHom Γ (wkNf x t) (wkNf x t')
wkNeH : (x : Var Γ A) {spr tql : Ne (Γ - x) B} → NeHom (Γ - x) spr tql → NeHom Γ (wkNe x spr) (wkNe x tql)
wkSpH : (x : Var Γ A) {ts ts' : Sp (Γ - x) B C} → SpHom (Γ - x) ts ts' → SpHom Γ (wkSp x ts) (wkSp x ts')

wkNfH x (lam m) = lam (wkNfH (vs x) m)
wkNfH x (ne m)  = ne (wkNeH x m)

wkNeH {Γ} x {S ◃ P ◃ R} {T ◃ Q ◃ L} (f ◃ g ◃ h) = f ◃ g′ ◃ h′
  where
  N  = wkNe x (S ◃ P ◃ R)
  N' = wkNe x (T ◃ Q ◃ L)

  g′ : {C : Kind} (y : Var Γ C) (s : S) → N' .Ne.P y (f s) → N .Ne.P y s
  g′ y s q with eq x y
  ... | diff .x y′ = g y′ s q

  h′ : {C : Kind} (y : Var Γ C) (s : S) (q : N' .Ne.P y (f s))
     → SpHom Γ (N .Ne.R y s (g′ y s q)) (N' .Ne.R y (f s) q)
  h′ y s q with eq x y
  ... | diff .x y′ = wkSpH x (h y′ s q)

wkSpH x ε        = ε
wkSpH x (m , ms) = wkNfH x m , wkSpH x ms

-- substitution, functorial in the term and in the substituted term

enH : {t t' : Nf Γ *} → NfHom Γ t t' → NeHom Γ (en t) (en t')
enH (ne m) = m

-- the neutral case, given the morphisms V at the occurrences of x
-- and W at the other variables
subNe : (x : Var Γ A) (u u' : Nf (Γ - x) A) (spr tql : Ne Γ *)
  (f : Ne.S spr → Ne.S tql)
  (g : {C : Kind} (y : Var Γ C) (s : Ne.S spr) → Ne.P tql y (f s) → Ne.P spr y s)
  (V : (s : Ne.S spr) (q : Ne.P tql x (f s))
     → NeHom (Γ - x) (en (u  ◇ (Ne.R spr x s (g x s q) < x := u  >)))
                     (en (u' ◇ (Ne.R tql x (f s) q     < x := u' >))))
  (W : {C : Kind} (y : Var (Γ - x) C) (s : Ne.S spr) (q : Ne.P tql (wkv x y) (f s))
     → SpHom (Γ - x) (Ne.R spr (wkv x y) s (g (wkv x y) s q) < x := u  >)
                     (Ne.R tql (wkv x y) (f s) q              < x := u' >))
  → NeHom (Γ - x) (en (ne spr [ x := u ])) (en (ne tql [ x := u' ]))
subNe {Γ} x u u' (S ◃ P ◃ R) (T ◃ Q ◃ L) f g V W = f₁ ◃ g₁ ◃ h₁
  where
  N  = en (ne (S ◃ P ◃ R) [ x := u ])
  N' = en (ne (T ◃ Q ◃ L) [ x := u' ])

  f₁ : N .Ne.S → N' .Ne.S
  f₁ (s , k) = f s , λ q → V s q .NeHom.f (k (g x s q))

  g₁ : {C : Kind} (y : Var (Γ - x) C) (s : N .Ne.S) → N' .Ne.P y (f₁ s) → N .Ne.P y s
  g₁ y (s , k) (inj₁ q)        = inj₁ (g (wkv x y) s q)
  g₁ y (s , k) (inj₂ (q , q')) = inj₂ (g x s q , V s q .NeHom.g y (k (g x s q)) q')

  h₁ : {C : Kind} (y : Var (Γ - x) C) (s : N .Ne.S) (q : N' .Ne.P y (f₁ s))
     → SpHom (Γ - x) (N .Ne.R y s (g₁ y s q)) (N' .Ne.R y (f₁ s) q)
  h₁ y (s , k) (inj₁ q)        = W y s q
  h₁ y (s , k) (inj₂ (q , q')) = V s q .NeHom.h y (k (g x s q)) q'

subNfH : {t t' : Nf Γ B} → NfHom Γ t t' → (x : Var Γ A) {u u' : Nf (Γ - x) A}
       → NfHom (Γ - x) u u' → NfHom (Γ - x) (t [ x := u ]) (t' [ x := u' ])
subSpH : {ts ts' : Sp Γ B C} → SpHom Γ ts ts' → (x : Var Γ A) {u u' : Nf (Γ - x) A}
       → NfHom (Γ - x) u u' → SpHom (Γ - x) (ts < x := u >) (ts' < x := u' >)
nappH  : {t t' : Nf Γ (A ⇒ B)} {u u' : Nf Γ A}
       → NfHom Γ t t' → NfHom Γ u u' → NfHom Γ (napp t u) (napp t' u')
◇H     : {t t' : Nf Γ A} {ts ts' : Sp Γ A B}
       → NfHom Γ t t' → SpHom Γ ts ts' → NfHom Γ (t ◇ ts) (t' ◇ ts')

subNfH (lam m) x mu = lam (subNfH m (vs x) (wkNfH vz mu))
subNfH {t = ne spr} {ne tql} (ne (f ◃ g ◃ h)) x {u} {u'} mu =
  ne (subNe x u u' spr tql f g
        (λ s q → enH (◇H mu (subSpH (h x s q) x mu)))
        (λ y s q → subSpH (h (wkv x y) s q) x mu))

subSpH ε        x mu = ε
subSpH (m , ms) x mu = subNfH m x mu , subSpH ms x mu

nappH (lam m) mu = subNfH m vz mu

◇H m ε        = m
◇H m (n , ns) = ◇H (nappH m n) ns

-- the functor napp H : Nf Γ A → Nf Γ B

napp₁ : (H : Nf Γ (A ⇒ B)) {u u' : Nf Γ A} → NfHom Γ u u' → NfHom Γ (napp H u) (napp H u')
napp₁ H m = nappH (idNf H) m


{- the functor laws -}

-- weakening

wk-idNf : (x : Var Γ A) (t : Nf (Γ - x) B) → wkNfH x (idNf t) ≡ idNf (wkNf x t)
wk-idNe : (x : Var Γ A) (spr : Ne (Γ - x) B) → wkNeH x (idNe spr) ≡ idNe (wkNe x spr)
wk-idSp : (x : Var Γ A) (ts : Sp (Γ - x) B C) → wkSpH x (idSp ts) ≡ idSp (wkSp x ts)

wk-idNf x (lam t)  i = lam (wk-idNf (vs x) t i)
wk-idNf x (ne spr) i = ne (wk-idNe x spr i)

wk-idNe {Γ} x (S ◃ P ◃ R) = NeHom≡ pt
  where
  N = wkNe x (S ◃ P ◃ R)
  M = wkNeH x (idNe (S ◃ P ◃ R))
  pt : {C : Kind} (y : Var Γ C) (s : S) (q : N .Ne.P y s)
     → _≡_ {A = Σ[ p ∈ N .Ne.P y s ] SpHom Γ (N .Ne.R y s p) (N .Ne.R y s q)}
           (M .NeHom.g y s q , M .NeHom.h y s q) (q , idSp (N .Ne.R y s q))
  pt y s q with eq x y
  ... | diff .x y′ = λ i → q , wk-idSp x (R y′ s q) i

wk-idSp x ε        i = ε
wk-idSp x (t , ts) i = wk-idNf x t i , wk-idSp x ts i

wk-∘Nf : (x : Var Γ A) {t t' t'' : Nf (Γ - x) B} (m' : NfHom (Γ - x) t' t'') (m : NfHom (Γ - x) t t')
       → wkNfH x (m' ∘nf m) ≡ wkNfH x m' ∘nf wkNfH x m
wk-∘Ne : (x : Var Γ A) {spr tql vwx : Ne (Γ - x) B} (m' : NeHom (Γ - x) tql vwx) (m : NeHom (Γ - x) spr tql)
       → wkNeH x (m' ∘ne m) ≡ wkNeH x m' ∘ne wkNeH x m
wk-∘Sp : (x : Var Γ A) {ts ts' ts'' : Sp (Γ - x) B C} (m' : SpHom (Γ - x) ts' ts'') (m : SpHom (Γ - x) ts ts')
       → wkSpH x (m' ∘sp m) ≡ wkSpH x m' ∘sp wkSpH x m

wk-∘Nf x (lam m') (lam m) i = lam (wk-∘Nf (vs x) m' m i)
wk-∘Nf x (ne m')  (ne m)  i = ne (wk-∘Ne x m' m i)

wk-∘Ne {Γ} x {spr@(S ◃ _ ◃ _)} {_ ◃ _ ◃ _} {wmv@(_ ◃ _ ◃ _)} m'@(f' ◃ g' ◃ h') m@(f ◃ g ◃ h) = NeHom≡ pt
  where
  N  = wkNe x spr
  N'' = wkNe x wmv
  M  = wkNeH x (m' ∘ne m)
  M₂ = wkNeH x m' ∘ne wkNeH x m
  pt : {C : Kind} (y : Var Γ C) (s : S) (q : N'' .Ne.P y (f' (f s)))
     → _≡_ {A = Σ[ p ∈ N .Ne.P y s ] SpHom Γ (N .Ne.R y s p) (N'' .Ne.R y (f' (f s)) q)}
           (M .NeHom.g y s q , M .NeHom.h y s q) (M₂ .NeHom.g y s q , M₂ .NeHom.h y s q)
  pt y s q with eq x y
  ... | diff .x y′ = λ i → g y′ s (g' y′ (f s) q) , wk-∘Sp x (h' y′ (f s) q) (h y′ s (g' y′ (f s) q)) i

wk-∘Sp x ε          ε        i = ε
wk-∘Sp x (m' , ms') (m , ms) i = wk-∘Nf x m' m i , wk-∘Sp x ms' ms i

-- en

en-id : (t : Nf Γ *) → enH (idNf t) ≡ idNe (en t)
en-id (ne spr) = refl

en-∘ : {t t' t'' : Nf Γ *} (m' : NfHom Γ t' t'') (m : NfHom Γ t t') → enH (m' ∘nf m) ≡ enH m' ∘ne enH m
en-∘ (ne m') (ne m) = refl

-- the neutral case: identities and composites of V and W give
-- identities and composites, case by case definitionally

subNe-id : (x : Var Γ A) (u : Nf (Γ - x) A) (spr : Ne Γ *)
  → subNe x u u spr spr (λ s → s) (λ y s q → q) (λ s q → idNe _) (λ y s q → idSp _)
  ≡ idNe (en (ne spr [ x := u ]))
subNe-id x u (S ◃ P ◃ R) = NeHom≡ λ { y s (inj₁ q) → refl ; y s (inj₂ q) → refl }

subNe-∘ : (x : Var Γ A) (u u' u'' : Nf (Γ - x) A) (spr tql wmv : Ne Γ *)
  (f : Ne.S spr → Ne.S tql) (g : {C : Kind} (y : Var Γ C) (s : Ne.S spr) → Ne.P tql y (f s) → Ne.P spr y s)
  (f' : Ne.S tql → Ne.S wmv) (g' : {C : Kind} (y : Var Γ C) (s : Ne.S tql) → Ne.P wmv y (f' s) → Ne.P tql y s)
  (V : (s : Ne.S spr) (q : Ne.P tql x (f s))
     → NeHom (Γ - x) (en (u ◇ (Ne.R spr x s (g x s q) < x := u >))) (en (u' ◇ (Ne.R tql x (f s) q < x := u' >))))
  (W : {C : Kind} (y : Var (Γ - x) C) (s : Ne.S spr) (q : Ne.P tql (wkv x y) (f s))
     → SpHom (Γ - x) (Ne.R spr (wkv x y) s (g (wkv x y) s q) < x := u >) (Ne.R tql (wkv x y) (f s) q < x := u' >))
  (V' : (s : Ne.S tql) (q : Ne.P wmv x (f' s))
     → NeHom (Γ - x) (en (u' ◇ (Ne.R tql x s (g' x s q) < x := u' >))) (en (u'' ◇ (Ne.R wmv x (f' s) q < x := u'' >))))
  (W' : {C : Kind} (y : Var (Γ - x) C) (s : Ne.S tql) (q : Ne.P wmv (wkv x y) (f' s))
     → SpHom (Γ - x) (Ne.R tql (wkv x y) s (g' (wkv x y) s q) < x := u' >) (Ne.R wmv (wkv x y) (f' s) q < x := u'' >))
  → subNe x u u'' spr wmv (λ s → f' (f s)) (λ y s q → g y s (g' y (f s) q))
      (λ s q → V' (f s) q ∘ne V s (g' x (f s) q))
      (λ y s q → W' y (f s) q ∘sp W y s (g' (wkv x y) (f s) q))
  ≡ subNe x u' u'' tql wmv f' g' V' W' ∘ne subNe x u u' spr tql f g V W
subNe-∘ x u u' u'' (_ ◃ _ ◃ _) (_ ◃ _ ◃ _) (_ ◃ _ ◃ _) f g f' g' V W V' W' =
  NeHom≡ λ { y s (inj₁ q) → refl ; y s (inj₂ q) → refl }

-- substitution preserves identities

sub-idNf : (t : Nf Γ B) (x : Var Γ A) (u : Nf (Γ - x) A)
         → subNfH (idNf t) x (idNf u) ≡ idNf (t [ x := u ])
sub-idSp : (ts : Sp Γ B C) (x : Var Γ A) (u : Nf (Γ - x) A)
         → subSpH (idSp ts) x (idNf u) ≡ idSp (ts < x := u >)
napp-id  : (t : Nf Γ (A ⇒ B)) (u : Nf Γ A) → nappH (idNf t) (idNf u) ≡ idNf (napp t u)
◇-id     : (t : Nf Γ A) (ts : Sp Γ A B) → ◇H (idNf t) (idSp ts) ≡ idNf (t ◇ ts)

sub-idNf (lam t) x u =
  (λ i → lam (subNfH (idNf t) (vs x) (wk-idNf vz u i))) ∙ (λ i → lam (sub-idNf t (vs x) (wkNf vz u) i))
sub-idNf (ne spr@(S ◃ P ◃ R)) x u =
  (λ i → ne (subNe x u u spr spr (λ s → s) (λ y s q → q)
                (λ s q → V≡ s q i) (λ y s q → sub-idSp (R (wkv x y) s q) x u i)))
  ∙ (λ i → ne (subNe-id x u spr i))
  where
  V≡ : (s : S) (q : P x s)
     → enH (◇H (idNf u) (subSpH (idSp (R x s q)) x (idNf u))) ≡ idNe (en (u ◇ (R x s q < x := u >)))
  V≡ s q = (λ i → enH (◇H (idNf u) (sub-idSp (R x s q) x u i)))
         ∙ (λ i → enH (◇-id u (R x s q < x := u >) i))
         ∙ en-id (u ◇ (R x s q < x := u >))

sub-idSp ε        x u i = ε
sub-idSp (t , ts) x u i = sub-idNf t x u i , sub-idSp ts x u i

napp-id (lam t) u = sub-idNf t vz u

◇-id t ε        = refl
◇-id t (u , us) = (λ i → ◇H (napp-id t u i) (idSp us)) ∙ ◇-id (napp t u) us

-- substitution preserves composition

sub-∘Nf : {t t' t'' : Nf Γ B} (m' : NfHom Γ t' t'') (m : NfHom Γ t t') (x : Var Γ A)
          {u u' u'' : Nf (Γ - x) A} (n' : NfHom (Γ - x) u' u'') (n : NfHom (Γ - x) u u')
        → subNfH (m' ∘nf m) x (n' ∘nf n) ≡ subNfH m' x n' ∘nf subNfH m x n
sub-∘Sp : {ts ts' ts'' : Sp Γ B C} (m' : SpHom Γ ts' ts'') (m : SpHom Γ ts ts') (x : Var Γ A)
          {u u' u'' : Nf (Γ - x) A} (n' : NfHom (Γ - x) u' u'') (n : NfHom (Γ - x) u u')
        → subSpH (m' ∘sp m) x (n' ∘nf n) ≡ subSpH m' x n' ∘sp subSpH m x n
napp-∘  : {t t' t'' : Nf Γ (A ⇒ B)} {u u' u'' : Nf Γ A}
          (m' : NfHom Γ t' t'') (m : NfHom Γ t t') (n' : NfHom Γ u' u'') (n : NfHom Γ u u')
        → nappH (m' ∘nf m) (n' ∘nf n) ≡ nappH m' n' ∘nf nappH m n
◇-∘     : {t t' t'' : Nf Γ A} {ts ts' ts'' : Sp Γ A B}
          (m' : NfHom Γ t' t'') (m : NfHom Γ t t') (ns' : SpHom Γ ts' ts'') (ns : SpHom Γ ts ts')
        → ◇H (m' ∘nf m) (ns' ∘sp ns) ≡ ◇H m' ns' ∘nf ◇H m ns

sub-∘Nf (lam m') (lam m) x n' n =
  (λ i → lam (subNfH (m' ∘nf m) (vs x) (wk-∘Nf vz n' n i)))
  ∙ (λ i → lam (sub-∘Nf m' m (vs x) (wkNfH vz n') (wkNfH vz n) i))
sub-∘Nf {t = ne spr} {ne tql} {ne wmv} (ne (f' ◃ g' ◃ h')) (ne (f ◃ g ◃ h)) x {u} {u'} {u''} n' n =
  (λ i → ne (subNe x u u'' spr wmv (λ s → f' (f s)) (λ y s q → g y s (g' y (f s) q))
                (λ s q → V≡ s q i)
                (λ y s q → sub-∘Sp (h' (wkv x y) (f s) q) (h (wkv x y) s (g' (wkv x y) (f s) q)) x n' n i)))
  ∙ (λ i → ne (subNe-∘ x u u' u'' spr tql wmv f g f' g'
                 (λ s q → enH (◇H n (subSpH (h x s q) x n)))
                 (λ y s q → subSpH (h (wkv x y) s q) x n)
                 (λ s q → enH (◇H n' (subSpH (h' x s q) x n')))
                 (λ y s q → subSpH (h' (wkv x y) s q) x n') i))
  where
  V≡ : (s : Ne.S spr) (q : Ne.P wmv x (f' (f s)))
     → enH (◇H (n' ∘nf n) (subSpH (h' x (f s) q ∘sp h x s (g' x (f s) q)) x (n' ∘nf n)))
     ≡ enH (◇H n' (subSpH (h' x (f s) q) x n')) ∘ne enH (◇H n (subSpH (h x s (g' x (f s) q)) x n))
  V≡ s q = (λ i → enH (◇H (n' ∘nf n) (sub-∘Sp h'q hq x n' n i)))
         ∙ (λ i → enH (◇-∘ n' n (subSpH h'q x n') (subSpH hq x n) i))
         ∙ en-∘ (◇H n' (subSpH h'q x n')) (◇H n (subSpH hq x n))
    where h'q = h' x (f s) q
          hq  = h x s (g' x (f s) q)

sub-∘Sp ε          ε        x n' n i = ε
sub-∘Sp (m' , ms') (m , ms) x n' n i = sub-∘Nf m' m x n' n i , sub-∘Sp ms' ms x n' n i

napp-∘ (lam m') (lam m) n' n = sub-∘Nf m' m vz n' n

◇-∘ m' m ε          ε        = refl
◇-∘ m' m (n' , ns') (n , ns) =
  (λ i → ◇H (napp-∘ m' m n' n i) (ns' ∘sp ns)) ∙ ◇-∘ (nappH m' n') (nappH m n) ns' ns

-- hence napp H is a functor Nf Γ A → Nf Γ B, in particular HCont A → HCont B

napp₁-id : (H : Nf Γ (A ⇒ B)) (u : Nf Γ A) → napp₁ H (idNf u) ≡ idNf (napp H u)
napp₁-id = napp-id

napp₁-∘ : (H : Nf Γ (A ⇒ B)) {u u' u'' : Nf Γ A} (m' : NfHom Γ u' u'') (m : NfHom Γ u u')
        → napp₁ H (m' ∘nf m) ≡ napp₁ H m' ∘nf napp₁ H m
napp₁-∘ H m' m = (λ i → nappH (idlNf (idNf H) (~ i)) (m' ∘nf m)) ∙ napp-∘ (idNf H) (idNf H) m' m

{- Algebraic Structures -}

Πnf : (I : Type) → (I → Nf Γ A) → Nf Γ A
Πnf {Γ} {A ⇒ B} I ts = lam (Πnf I (λ i → ap (ts i)))
Πnf {Γ} {*} I ts = ne (S ◃ P ◃ R)
  where
  S : Type
  S = (i : I) → en (ts i) .Ne.S

  P : Var Γ A → S → Type
  P x f = Σ[ i ∈ I ] en (ts i) .Ne.P x (f i)

  R : (x : Var Γ A) (s : S) → P x s → Sp Γ A *
  R x f (i , p) = en (ts i) .Ne.R x (f i) p

Σnf : (I : Type) → (I → Nf Γ A) → Nf Γ A
Σnf {Γ} {A ⇒ B} I ts = lam (Σnf I (λ i → ap (ts i)))
Σnf {Γ} {*} I ts = ne (S ◃ P ◃ R)
  where
  S : Type
  S = Σ[ i ∈ I ] en (ts i) .Ne.S

  P : Var Γ A → S → Type
  P x (i , s) = en (ts i) .Ne.P x s

  R : (x : Var Γ A) (s : S) → P x s → Sp Γ A *
  R x (i , s) p = en (ts i) .Ne.R x s p

infix 2 Σnf-syntax
Σnf-syntax : (I : Type) → (I → Nf Γ A) → Nf Γ A
Σnf-syntax = Σnf
syntax Σnf-syntax A (λ x → B) = Σnf[ x ∈ A ] B

infix 2 Πnf-syntax
Πnf-syntax : (I : Type) → (I → Nf Γ A) → Nf Γ A
Πnf-syntax = Πnf
syntax Πnf-syntax A (λ x → B) = Πnf[ x ∈ A ] B
-}
\end{code}
