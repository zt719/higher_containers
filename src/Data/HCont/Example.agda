{-# OPTIONS --cubical #-}

module Data.HCont.Example where

open import Prelude
open import Data.HCont.Base
open import Data.HCont.Morphism

------------------------------------------------------------------------
-- α : X × F X → F (X × X), α (x , u) = F₁ (λ y → x , y) u
--
-- as a morphism of higher-order containers of kind (* ⇒ *) ⇒ * ⇒ *.
-- In the context Γ₂ = • ▹ (* ⇒ *) ▹ *, the variable F is vs vz and X is
-- vz. The inner morphism underneath F needs the outer X, which it finds
-- in the glued monomial.

Γ₂ : Con
Γ₂ = • ▹ (* ⇒ *) ▹ *

-- x
Xne : Ne Γ₂ *
Xne = ⊤ ◃ λ _ → P + R
  where
  P : Var Γ₂ A → Type
  P vz = ⊤
  P (vs vz) = ⊥
  P (vs (vs ()))

  R : (x : Var Γ₂ A) → P x → Sp Γ₂ A *
  R vz _ = ε
  R (vs vz) ()
  R (vs (vs ())) _

-- x × x
X×Xne : Ne Γ₂ *
X×Xne = ⊤ ◃ λ _ → P + R
  where
  P : Var Γ₂ A → Type
  P vz = Bool
  P (vs vz) = ⊥
  P (vs (vs ()))

  R : (x : Var Γ₂ A) → P x → Sp Γ₂ A *
  R vz _ = ε
  R (vs vz) ()
  R (vs (vs ())) _

-- x × f x
X×FXne : Ne Γ₂ *
X×FXne = ⊤ ◃ λ _ → P + R
  where
  P : Var Γ₂ A → Type
  P vz = ⊤
  P (vs vz) = ⊤
  P (vs (vs ()))

  R : (x : Var Γ₂ A) → P x → Sp Γ₂ A *
  R vz _ = ε
  R (vs vz) _ = ne Xne , ε
  R (vs (vs ())) _

-- f (x × x)
F[X×X]ne : Ne Γ₂ *
F[X×X]ne = ⊤ ◃ λ _ → P + R
  where
  P : Var Γ₂ A → Type
  P vz = ⊥
  P (vs vz) = ⊤
  P (vs (vs ()))

  R : (x : Var Γ₂ A) → P x → Sp Γ₂ A *
  R vz ()
  R (vs vz) _ = ne X×Xne , ε
  R (vs (vs ())) _

X×FXᴴ F[X×X]ᴴ : HCont ((* ⇒ *) ⇒ * ⇒ *)
X×FXᴴ = lam (lam (ne X×FXne))
F[X×X]ᴴ = lam (lam (ne F[X×X]ne))

-- The inner morphism: the X-positions of its source are inj₁ tt (the
-- outer x) and inj₂ tt (the inner y).

pairHom : NeHom (Ne.M X×FXne tt ⋉Ne Xne) X×Xne
pairHom = (λ _ → tt) ◃ fP ◃ fR
  where
  H = Ne.M X×FXne tt ⋉Ne Xne
  fP : (s : ⊤) (x : Var Γ₂ A) → Mon.P (Ne.M X×Xne tt) x → Mon.P (Ne.M H s) x
  fP _ vz true = inj₁ tt
  fP _ vz false = inj₂ tt
  fP _ (vs vz) ()
  fP _ (vs (vs ())) _

  fR : (s : ⊤) (x : Var Γ₂ A) (q : Mon.P (Ne.M X×Xne tt) x)
     → SpHom (Ne.M H s ⋉Sp Mon.R (Ne.M H s) x (fP s x q)) (Mon.R (Ne.M X×Xne tt) x q)
  fR _ vz true = ε
  fR _ vz false = ε
  fR _ (vs vz) ()
  fR _ (vs (vs ())) _

αHom : HContHom X×FXᴴ F[X×X]ᴴ
αHom = lam (lam (ne ((λ _ → tt) ◃ fP ◃ fR)))
  where
  fP : (s : ⊤) (x : Var Γ₂ A) → Mon.P (Ne.M F[X×X]ne tt) x → Mon.P (Ne.M X×FXne s) x
  fP _ vz ()
  fP _ (vs vz) _ = tt
  fP _ (vs (vs ())) _

  fR : (s : ⊤) (x : Var Γ₂ A) (q : Mon.P (Ne.M F[X×X]ne tt) x)
     → SpHom (Ne.M X×FXne s ⋉Sp Mon.R (Ne.M X×FXne s) x (fP s x q)) (Mon.R (Ne.M F[X×X]ne tt) x q)
  fR _ vz ()
  fR _ (vs vz) _ = ne pairHom , ε
  fR _ (vs (vs ())) _
