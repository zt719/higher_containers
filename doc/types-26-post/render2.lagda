\begin{code}

{-# OPTIONS --cubical #-}

open import Prelude hiding (lift)

lift : (X : Type) (F : Type → Type)
       {F₁ : {X Y : Type} → (X → Y) → F X → F Y}
     → F X → ⊤ ⊎ F X
lift X F {F₁} fx = inj₂ (F₁ (λ x → x) fx)
\end{code}
