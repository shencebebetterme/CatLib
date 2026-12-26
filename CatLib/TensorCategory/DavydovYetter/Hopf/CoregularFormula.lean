/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:27:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CoregularReduced

/-! # Evaluation of the differential in GHS (4.33)
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "c" => coadjointIso k H
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "res" => CategoryTheory.Functor.obj (V)
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "P" => MonadBar.term (T₀)
open AugmentedHochschild
local notation "L" => fun X => Monad.Algebra.A (CategoryTheory.Functor.obj (E₀) X)
local notation "t" => fun X => MonadBar.tail (T₀) (CategoryTheory.Functor.obj (E₀) X)
local notation "w₀" => fun X => word k H (L X)
local notation "D" => Module.Dual k H
local notation "K" => 𝟙_ (RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "Q" => coregularCoefficient k H
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "X" => CategoryTheory.Functor.obj (F) (K)
local notation "X'" => CategoryTheory.Functor.obj (F) (Q)
local notation "ε₀" => Bialgebra.counitAlgHom k (ReverseDual k H)
local notation "R" => Monad.comparison (HopfDouble.Relative.adjunction (T))

omit [FiniteDimensional k H] in
theorem evaluate_internal {S : Type*} (m : S → S → S) (n : ℕ)
    (f : (Fin n → S) → Module.Dual k H) (w : Fin (n+1) → S) (h : H) :
    internalFaces m n f w h = internalFaces m n (fun v => f v h) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [internalFaces, internalFaces, LinearMap.sub_apply, ih]

local notation "d" => MonadBar.differential (T₀) (CategoryTheory.Functor.obj (E₀) X)
  (CategoryTheory.Functor.obj (E₀) X')

/-- The differential as an identity in the linear dual. -/
theorem coregular_d (n : ℕ) (g : P (L X) n ⟶ L X') (w : Fin (n+1) → A) :
    value k H (n+1) (d n g) w =
      betaCoregular k H (w 0) (value k H n g (w ∘ Fin.succ)) -
        internalFaces (· * ·) n (value k H n g) w -
        ((-1 : ℤ)^n) • ((w (Fin.last n)).ofConv (Coopposite.of (1 : H)) •
          value k H n g (w ∘ Fin.castSucc)) := by
  refine (differential_word k H (X) (X') n g w (1 : k)).trans ?_
  let p := w (Fin.last n)
  have hx : (X).ρ ((j₀) p) (1 : k) = p.ofConv (Coopposite.of (1 : H)) :=
    (double_unit k H p 1).trans (mul_one (p.ofConv (Coopposite.of (1 : H))))
  refine congrArg₂ (fun a b : D => a - b)
    (congrArg₂ (fun a b : D => a - b) (double_coregular k H (w 0) _) rfl) ?_
  apply congrArg (fun z : D => (-1 : ℤ)^n • z)
  exact (congrArg (fun z : k => g.hom.hom (w₀ X n (w ∘ Fin.castSucc) z)) hx).trans
    (scaled_value k H n g (w ∘ Fin.castSucc) _)

variable {ι : Type*} {κ : ι → Type*}

/-- GHS (4.33), for all coproduct expansions. -/
theorem coregular_d_apply (n : ℕ) (g : P (L X) n ⟶ L X') (w : Fin (n+1) → A)
    (h : H) (r : Coalgebra.Repr k h ι) (s : ∀ i, Coalgebra.Repr k (r.left i) (κ i)) :
    value k H (n+1) (d n g) w h =
      (∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (w 0).ofConv (Coopposite.of (antipode k ((s i).left j) * r.right i)) *
          value k H n g (w ∘ Fin.succ) ((s i).right j)) -
      internalFaces (· * ·) n (fun v => value k H n g v h) w -
        ((-1 : ℤ)^n) • (value k H n g (w ∘ Fin.castSucc) h *
          (w (Fin.last n)).ofConv (Coopposite.of (1 : H))) := by
  rw [coregular_d, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm, evaluate_internal, betaCoregular_apply k H _ _ h r s]

end CatLib.DavydovYetter.Hopf
