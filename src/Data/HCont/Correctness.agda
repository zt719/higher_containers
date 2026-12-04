{-# OPTIONS --cubical #-}

-- The type interpretation commutes with hereditary substitution, and
-- hence with application:
--
--   H⟦ napp t u ⟧ ≡ H⟦ t ⟧ H⟦ u ⟧
--
-- The equations at kind * are paths between types, obtained from
-- isomorphisms by univalence; at higher kinds they are pointwise.

module Data.HCont.Correctness where

open import Prelude
open import Univalence
open import Data.HCont.Base

------------------------------------------------------------------------
-- Generic isomorphisms

Πv : (Γ : Con) → ({C : Ty} → Var Γ C → Type) → Type
Πv Γ F = {C : Ty} (z : Var Γ C) → F z

-- Splitting off the last variable of a context

module _ {Γ : Con} {B : Ty} (F : {C : Ty} → Var (Γ ▹ B) C → Type) where

  caseVar : F vz → Πv Γ (λ z → F (vs z)) → Πv (Γ ▹ B) F
  caseVar a g vz = a
  caseVar a g (vs z) = g z

  caseVar-η : (h : Πv (Γ ▹ B) F) {C : Ty} (z : Var (Γ ▹ B) C)
            → caseVar (h vz) (λ z → h (vs z)) z ≡ h z
  caseVar-η h vz = refl
  caseVar-η h (vs z) = refl

  Πv▹ : Πv (Γ ▹ B) F ≡ (F vz × Πv Γ (λ z → F (vs z)))
  Πv▹ = isoToPath (iso (λ h → h vz , λ z → h (vs z))
                       (λ (a , g) → caseVar a g)
                       (λ _ → refl)
                       (λ h i {C} z → caseVar-η h z i))

×-swap : {X Y Z : Type} → (X × (Y × Z)) ≡ (Y × (X × Z))
×-swap = isoToPath (iso (λ (x , y , z) → y , x , z) (λ (y , x , z) → x , y , z)
                        (λ _ → refl) (λ _ → refl))

-- Splitting off an arbitrary variable x

split : (x : Var Γ A) (F : {C : Ty} → Var Γ C → Type)
      → Πv Γ F ≡ (F x × Πv (Γ - x) (λ y → F (wkv x y)))
split vz F = Πv▹ F
split {Γ ▹ B} (vs x) F =
  Πv▹ F
  ∙ (λ i → F vz × split x (λ z → F (vs z)) i)
  ∙ ×-swap
  ∙ (λ i → F (vs x) × Πv▹ (λ y → F (wkv (vs x) y)) (~ i))

-- A factor indexed by an empty type can be dropped

drop⊥ : {X Y : Type} {K : X → Type} → (X → ⊥) → (((a : X) → K a) × Y) ≡ Y
drop⊥ h = isoToPath (iso (λ (_ , y) → y) (λ y → (λ a → ⊥-elim (h a)) , y)
                         (λ _ → refl)
                         (λ (f , y) i → (λ a → ⊥-elim {A = ⊥-elim (h a) ≡ f a} (h a) i) , y))

-- Type-theoretic axiom of choice

choice : {X : Type} {T : X → Type} {G : (p : X) → T p → Type}
       → ((p : X) → Σ (T p) (G p)) ≡ Σ ((p : X) → T p) (λ f → (p : X) → G p (f p))
choice = isoToPath (iso (λ h → (λ p → proj₁ (h p)) , λ p → proj₂ (h p))
                        (λ (f , g) p → f p , g p)
                        (λ _ → refl) (λ _ → refl))

Σ-assoc× : {S : Type} {T : S → Type} {G : (s : S) → T s → Type} {K : S → Type}
         → Σ S (λ s → Σ (T s) (G s) × K s)
           ≡ Σ (Σ S T) (λ (s , f) → G s f × K s)
Σ-assoc× = isoToPath (iso (λ (s , (f , g) , k) → (s , f) , g , k)
                          (λ ((s , f) , g , k) → s , (f , g) , k)
                          (λ _ → refl) (λ _ → refl))

-- Positions of a substituted neutral term: those of the other
-- variables, and those inside the inserted terms.

module _ {V : Ty → Type} {X : Type} (B′ : {D : Ty} → V D → Type)
         (Q : X → {D : Ty} → V D → Type)
         (H : {D : Ty} (y : V D) → B′ y ⊎ Σ X (λ p → Q p y) → Type) where

  private
    T₁ = ((p : X) {D : Ty} (y : V D) (q : Q p y) → H y (inj₂ (p , q)))
       × ({D : Ty} (y : V D) (b : B′ y) → H y (inj₁ b))
    T₂ = {D : Ty} (y : V D) (q : B′ y ⊎ Σ X (λ p → Q p y)) → H y q

    to : T₁ → T₂
    to (h , k) y (inj₁ b) = k y b
    to (h , k) y (inj₂ (p , q)) = h p y q

    from : T₂ → T₁
    from g = (λ p y q → g y (inj₂ (p , q))) , λ y b → g y (inj₁ b)

    to-from : (g : T₂) {D : Ty} (y : V D) (q : B′ y ⊎ Σ X (λ p → Q p y))
            → to (from g) y q ≡ g y q
    to-from g y (inj₁ b) = refl
    to-from g y (inj₂ (p , q)) = refl

  Π⊎ : T₁ ≡ T₂
  Π⊎ = isoToPath (iso to from (λ g i {D} y q → to-from g y q i) (λ _ → refl))

------------------------------------------------------------------------
-- Environments

ins : (x : Var Γ A) → ⟦ Γ - x ⟧c → ⟦ A ⟧k → ⟦ Γ ⟧c
ins vz γ a = γ , a
ins (vs x) (γ , b) a = ins x γ a , b

ins-x : (x : Var Γ A) (γ : ⟦ Γ - x ⟧c) (a : ⟦ A ⟧k) → ⟦ x ⟧v (ins x γ a) ≡ a
ins-x vz γ a = refl
ins-x (vs x) (γ , b) a = ins-x x γ a

ins-wkv : (x : Var Γ A) (y : Var (Γ - x) B) (γ : ⟦ Γ - x ⟧c) (a : ⟦ A ⟧k)
        → ⟦ wkv x y ⟧v (ins x γ a) ≡ ⟦ y ⟧v γ
ins-wkv vz y γ a = refl
ins-wkv (vs x) vz (γ , b) a = refl
ins-wkv (vs x) (vs y) (γ , b) a = ins-wkv x y γ a

------------------------------------------------------------------------
-- Weakening

wkP⊥ : (x : Var Γ A) (P : {D : Ty} → Var (Γ - x) D → Type) → wkP x P x → ⊥
wkP⊥ vz P p = p
wkP⊥ (vs x) P p = wkP⊥ x (λ y → P (vs y)) p

wkPβ : (x : Var Γ A) (P : {D : Ty} → Var (Γ - x) D → Type) (y : Var (Γ - x) B)
     → wkP x P (wkv x y) ≡ P y
wkPβ vz P y = refl
wkPβ (vs x) P vz = refl
wkPβ (vs x) P (vs y) = wkPβ x (λ y → P (vs y)) y

wkRβ : (x : Var Γ A) (P : {D : Ty} → Var (Γ - x) D → Type) {X : Ty → Type₁}
       (g : {D : Ty} (y : Var (Γ - x) D) → P y → X D) (y : Var (Γ - x) B)
     → PathP (λ i → wkPβ x P y i → X B) (wkR x P g (wkv x y)) (g y)
wkRβ vz P g y = refl
wkRβ (vs x) P g vz = refl
wkRβ (vs x) P g (vs y) = wkRβ x (λ y → P (vs y)) (λ y → g (vs y)) y

wkNfL : (x : Var Γ A) (t : Nf (Γ - x) B) (γ : ⟦ Γ - x ⟧c) (a : ⟦ A ⟧k)
      → ⟦ wkNf x t ⟧nf (ins x γ a) ≡ ⟦ t ⟧nf γ

wkSpL : (x : Var Γ A) (ts : Sp (Γ - x) B C) (γ : ⟦ Γ - x ⟧c) (a : ⟦ A ⟧k)
        (f : ⟦ B ⟧k) → ⟦ wkSp x ts ⟧sp (ins x γ a) f ≡ ⟦ ts ⟧sp γ f

wkNfL x (lam t) γ a i b = wkNfL (vs x) t (γ , b) a i
wkNfL {Γ} x (ne (S ◃ M)) γ a i = Σ S (λ s → path s i)
  where
  γ* = ins x γ a

  path : (s : S) → Πv Γ (λ z → (p : wkP x (Mon.P (M s)) z)
                        → ⟦ wkR x (Mon.P (M s)) (λ y p → wkSp x (Mon.R (M s) y p)) z p ⟧sp γ*
                            (⟦ z ⟧v γ*))
                 ≡ Πv (Γ - x) (λ y → (p : Mon.P (M s) y) → ⟦ Mon.R (M s) y p ⟧sp γ (⟦ y ⟧v γ))
  path s =
    split x _
    ∙ drop⊥ (wkP⊥ x P)
    ∙ (λ i → {D : Ty} (y : Var (Γ - x) D) (p : wkPβ x P y i)
           → ⟦ wkRβ x P g y i p ⟧sp γ* (⟦ wkv x y ⟧v γ*))
    ∙ (λ i → {D : Ty} (y : Var (Γ - x) D) (p : P y)
           → (cong (⟦ g y p ⟧sp γ*) (ins-wkv x y γ a) ∙ wkSpL x (Mon.R (M s) y p) γ a (⟦ y ⟧v γ)) i)
    where
    P = Mon.P (M s)
    g : {D : Ty} (y : Var (Γ - x) D) → P y → Sp Γ D *
    g y p = wkSp x (Mon.R (M s) y p)

wkSpL x ε γ a f = refl
wkSpL x (t , ts) γ a f =
  cong (λ v → ⟦ wkSp x ts ⟧sp (ins x γ a) (f v)) (wkNfL x t γ a)
  ∙ wkSpL x ts γ a (f (⟦ t ⟧nf γ))

------------------------------------------------------------------------
-- Substitution

enL : (n : Nf Γ *) (γ : ⟦ Γ ⟧c) → ⟦ n ⟧nf γ ≡ ⟦ en n ⟧ne γ
enL (ne k) γ = refl

neΣ : (n : Ne Γ *) (γ : ⟦ Γ ⟧c)
    → ⟦ n ⟧ne γ ≡ Σ (Ne.S n) (λ t → Πv Γ (λ y → (q : NeP n y t) → ⟦ NeR n y t q ⟧sp γ (⟦ y ⟧v γ)))
neΣ (S ◃ M) γ = refl

subNfL : (t : Nf Γ B) (x : Var Γ A) (u : Nf (Γ - x) A) (γ : ⟦ Γ - x ⟧c)
       → ⟦ t [ x := u ] ⟧nf γ ≡ ⟦ t ⟧nf (ins x γ (⟦ u ⟧nf γ))

subSpL : (ts : Sp Γ B C) (x : Var Γ A) (u : Nf (Γ - x) A) (γ : ⟦ Γ - x ⟧c)
         (f : ⟦ B ⟧k) → ⟦ ts < x := u > ⟧sp γ f ≡ ⟦ ts ⟧sp (ins x γ (⟦ u ⟧nf γ)) f

nappL : (t : Nf Γ (A ⇒ B)) (u : Nf Γ A) (γ : ⟦ Γ ⟧c)
      → ⟦ napp t u ⟧nf γ ≡ ⟦ t ⟧nf γ (⟦ u ⟧nf γ)

◇L : (t : Nf Γ A) (ts : Sp Γ A B) (γ : ⟦ Γ ⟧c)
   → ⟦ t ◇ ts ⟧nf γ ≡ ⟦ ts ⟧sp γ (⟦ t ⟧nf γ)

subᵐL : (m : Mon Γ C) {D : Ty} (y : Var Γ D) (p : Mon.P m y)
        (x : Var Γ A) (u : Nf (Γ - x) A) (γ : ⟦ Γ - x ⟧c) (f : ⟦ D ⟧k)
      → ⟦ subᵐ m y p x u ⟧sp γ f ≡ ⟦ Mon.R m y p ⟧sp (ins x γ (⟦ u ⟧nf γ)) f

subNfL (lam t) x u γ i a =
  (subNfL t (vs x) (wkNf vz u) (γ , a)
   ∙ cong (λ v → ⟦ t ⟧nf (ins x γ v , a)) (wkNfL vz u γ a)) i
subNfL {Γ} (ne (S ◃ M)) x u γ =
  sym (cong (Σ S) (λ i s → perS s i) ∙ Σ-assoc× ∙ cong (Σ S′) (λ i sf → perSf sf i))
  where
  U = ⟦ u ⟧nf γ
  γ* = ins x γ U

  N : (s : S) → Mon.P (M s) x → Nf (Γ - x) *
  N s p = u ◇ subᵐ (M s) x p x u

  S′ : Type
  S′ = Σ[ s ∈ S ] ((p : Mon.P (M s) x) → Ne.S (en (N s p)))

  F : (s : S) {C : Ty} → Var Γ C → Type
  F s z = (p : Mon.P (M s) z) → ⟦ Mon.R (M s) z p ⟧sp γ* (⟦ z ⟧v γ*)

  argL : (s : S) (p : Mon.P (M s) x)
       → ⟦ Mon.R (M s) x p ⟧sp γ* (⟦ x ⟧v γ*)
         ≡ Σ (Ne.S (en (N s p))) (λ t → Πv (Γ - x) (λ y → (q : NeP (en (N s p)) y t)
             → ⟦ NeR (en (N s p)) y t q ⟧sp γ (⟦ y ⟧v γ)))
  argL s p =
    cong (⟦ Mon.R (M s) x p ⟧sp γ*) (ins-x x γ U)
    ∙ sym (subᵐL (M s) x p x u γ U)
    ∙ sym (◇L u (subᵐ (M s) x p x u) γ)
    ∙ enL (N s p) γ
    ∙ neΣ (en (N s p)) γ

  restL : (s : S) {D : Ty} (y : Var (Γ - x) D) (p : Mon.P (M s) (wkv x y))
        → ⟦ Mon.R (M s) (wkv x y) p ⟧sp γ* (⟦ wkv x y ⟧v γ*)
          ≡ ⟦ subᵐ (M s) (wkv x y) p x u ⟧sp γ (⟦ y ⟧v γ)
  restL s y p =
    cong (⟦ Mon.R (M s) (wkv x y) p ⟧sp γ*) (ins-wkv x y γ U)
    ∙ sym (subᵐL (M s) (wkv x y) p x u γ (⟦ y ⟧v γ))

  perS : (s : S)
       → Πv Γ (F s)
         ≡ (Σ ((p : Mon.P (M s) x) → Ne.S (en (N s p)))
              (λ f → (p : Mon.P (M s) x) → Πv (Γ - x) (λ y → (q : NeP (en (N s p)) y (f p))
                 → ⟦ NeR (en (N s p)) y (f p) q ⟧sp γ (⟦ y ⟧v γ)))
            × Πv (Γ - x) (λ y → (p : Mon.P (M s) (wkv x y))
                 → ⟦ subᵐ (M s) (wkv x y) p x u ⟧sp γ (⟦ y ⟧v γ)))
  perS s =
    split x (F s)
    ∙ (λ i → ((p : Mon.P (M s) x) → argL s p i)
             × ({D : Ty} (y : Var (Γ - x) D) (p : Mon.P (M s) (wkv x y)) → restL s y p i))
    ∙ (λ i → choice {X = Mon.P (M s) x} {T = λ p → Ne.S (en (N s p))}
                    {G = λ p t → Πv (Γ - x) (λ y → (q : NeP (en (N s p)) y t)
                           → ⟦ NeR (en (N s p)) y t q ⟧sp γ (⟦ y ⟧v γ))} i
             × Πv (Γ - x) (λ y → (p : Mon.P (M s) (wkv x y))
                → ⟦ subᵐ (M s) (wkv x y) p x u ⟧sp γ (⟦ y ⟧v γ)))

  perSf : ((s , f) : S′) → _
  perSf (s , f) =
    Π⊎ (λ y → Mon.P (M s) (wkv x y))
       (λ p y → NeP (en (N s p)) y (f p))
       _

subSpL ε x u γ f = refl
subSpL (t , ts) x u γ f =
  subSpL ts x u γ (f (⟦ t [ x := u ] ⟧nf γ))
  ∙ cong (λ v → ⟦ ts ⟧sp (ins x γ (⟦ u ⟧nf γ)) (f v)) (subNfL t x u γ)

subᵐL (P + R) y p x u γ f = subSpL (R y p) x u γ f

nappL (lam t) u γ = subNfL t vz u γ

◇L t ε γ = refl
◇L t (u , us) γ = ◇L (napp t u) us γ ∙ cong (⟦ us ⟧sp γ) (nappL t u γ)

------------------------------------------------------------------------
-- η-expansion: a variable is interpreted as itself

-- Interpretation of neutral terms of arbitrary kind

ΠK : (B : Ty) (P : {D : Ty} → Var Γ D → Type)
   → ({D : Ty} (y : Var Γ D) → P y → ⟦ B ⟧k) → ⟦ B ⟧k
ΠK {Γ} * P K = {D : Ty} (y : Var Γ D) (p : P y) → K y p
ΠK (A ⇒ C) P K a = ΠK C P (λ y p → K y p a)

semK : (B : Ty) (S : Type) → (S → ⟦ B ⟧k) → ⟦ B ⟧k
semK * S Ψ = Σ S Ψ
semK (A ⇒ C) S Ψ a = semK C S (λ s → Ψ s a)

neK : Ne Γ B → ⟦ Γ ⟧c → ⟦ B ⟧k
neK {B = B} n γ =
  semK B (Ne.S n) (λ s → ΠK B (λ y → NeP n y s) (λ y p → ⟦ NeR n y s p ⟧sp γ (⟦ y ⟧v γ)))

ΠK▹ : (C : Ty) (P′ : {D : Ty} → Var (Γ ▹ A) D → Type)
      (K′ : {D : Ty} (z : Var (Γ ▹ A) D) → P′ z → ⟦ C ⟧k) (h : P′ vz → ⊥)
      (K″ : {D : Ty} (y : Var Γ D) → P′ (vs y) → ⟦ C ⟧k)
    → ({D : Ty} (y : Var Γ D) (p : P′ (vs y)) → K′ (vs y) p ≡ K″ y p)
    → ΠK C P′ K′ ≡ ΠK C (λ y → P′ (vs y)) K″
ΠK▹ {Γ} * P′ K′ h K″ e =
  Πv▹ (λ z → (p : P′ z) → K′ z p)
  ∙ drop⊥ h
  ∙ (λ i → {D : Ty} (y : Var Γ D) (p : P′ (vs y)) → e y p i)
ΠK▹ (A ⇒ C) P′ K′ h K″ e i a =
  ΠK▹ C P′ (λ z p → K′ z p a) h (λ y p → K″ y p a) (λ y p j → e y p j a) i

appSpL : (ts : Sp Γ A (B ⇒ C)) (u : Nf Γ B) (γ : ⟦ Γ ⟧c) (f : ⟦ A ⟧k)
       → ⟦ appSp ts u ⟧sp γ f ≡ ⟦ ts ⟧sp γ f (⟦ u ⟧nf γ)
appSpL ε u γ f = refl
appSpL (t , ts) u γ f = appSpL ts u γ (f (⟦ t ⟧nf γ))

semK⊤ : (B : Ty) (Ψ : ⊤ → ⟦ B ⟧k) → semK B ⊤ Ψ ≡ Ψ tt
semK⊤ * Ψ = isoToPath (iso (λ (_ , y) → y) (λ y → tt , y) (λ _ → refl) (λ _ → refl))
semK⊤ (A ⇒ C) Ψ i a = semK⊤ C (λ s → Ψ s a) i

varPx : (x : Var Γ A) → varP x x
varPx vz = tt
varPx (vs x) = varPx x

varRx : (x : Var Γ A) → varR x x (varPx x) ≡ ε
varRx vz = refl
varRx (vs x) = cong (wkSp vz) (varRx x)

ΠKvar : (B : Ty) (x : Var Γ A) (K : {D : Ty} (y : Var Γ D) → varP x y → ⟦ B ⟧k)
      → ΠK B (λ y → varP x y) K ≡ K x (varPx x)
ΠKvar {Γ ▹ A} * vz K =
  Πv▹ (λ z → (p : varP vz z) → K z p)
  ∙ isoToPath (iso (λ (f , _) → f tt) (λ k → (λ _ → k) , λ y p → ⊥-elim p)
                   (λ _ → refl)
                   (λ (f , g) i → f , λ {D} y p → ⊥-elim {A = ⊥-elim p ≡ g y p} p i))
ΠKvar * (vs x) K =
  Πv▹ (λ z → (p : varP (vs x) z) → K z p)
  ∙ drop⊥ (λ p → p)
  ∙ ΠKvar * x (λ y p → K (vs y) p)
ΠKvar (A ⇒ C) x K i a = ΠKvar C x (λ y p → K y p a) i

ne2nfL : (n : Ne Γ B) (γ : ⟦ Γ ⟧c) → ⟦ ne2nf n ⟧nf γ ≡ neK n γ

nvarL : (x : Var Γ A) (γ : ⟦ Γ ⟧c) → ⟦ nvar x ⟧nf γ ≡ ⟦ x ⟧v γ

ne2nfL {B = *} n γ = neΣ n γ
ne2nfL {Γ} {B = A ⇒ C} n γ i a =
  (ne2nfL (shiftNe n) (γ , a)
   ∙ cong (semK C (Ne.S n))
       (λ j s → ΠK▹ C (λ z → NeP (shiftNe n) z s)
                      (λ z p → ⟦ NeR (shiftNe n) z s p ⟧sp (γ , a) (⟦ z ⟧v (γ , a)))
                      (λ ())
                      (λ y p → ⟦ NeR n y s p ⟧sp γ (⟦ y ⟧v γ) a)
                      (e s) j)) i
  where
  e : (s : Ne.S n) {D : Ty} (y : Var Γ D) (p : NeP n y s)
    → ⟦ NeR (shiftNe n) (vs y) s p ⟧sp (γ , a) (⟦ y ⟧v γ) ≡ ⟦ NeR n y s p ⟧sp γ (⟦ y ⟧v γ) a
  e s y p =
    appSpL (wkSp vz (NeR n y s p)) (nvar vz) (γ , a) (⟦ y ⟧v γ)
    ∙ cong (λ g → g (⟦ nvar vz ⟧nf (γ , a))) (wkSpL vz (NeR n y s p) γ a (⟦ y ⟧v γ))
    ∙ cong (⟦ NeR n y s p ⟧sp γ (⟦ y ⟧v γ)) (nvarL vz (γ , a))

nvarL {A = A} x γ =
  ne2nfL (mkNe ⊤ (λ y _ → varP x y) (λ y _ p → varR x y p)) γ
  ∙ semK⊤ A _
  ∙ ΠKvar A x (λ y p → ⟦ varR x y p ⟧sp γ (⟦ y ⟧v γ))
  ∙ cong (λ ts → ⟦ ts ⟧sp γ (⟦ x ⟧v γ)) (varRx x)

------------------------------------------------------------------------
-- The type interpretation commutes with application

H⟦napp⟧ : (t : HCont (A ⇒ B)) (u : HCont A) → ⟦ napp t u ⟧ ≡ ⟦ t ⟧ ⟦ u ⟧
H⟦napp⟧ t u = nappL t u (lift tt)
