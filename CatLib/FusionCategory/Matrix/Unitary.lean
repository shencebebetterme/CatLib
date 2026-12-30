/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:25 +08:00
-/
module

public import CatLib.FusionCategory.Matrix.Dagger
public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.Matrix.Coherent
public import CatLib.FusionCategory.Matrix.Fusion
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization

/-! # Unitary matrix models after a change of trivalent bases

A weighted adjoint equality can be checked in the coefficient field.
Square roots only enter in the subsequent choice of bases. The changed
matrices define a unitary fusion category with the original numbering.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib FSymbol
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace FSymbol

variable {S : Type*} {F G : S → S → S → S → S → S → ℂ}

/-- The adjoint test only needs squared lengths, even when the columns
of the associator are not normalized. -/
theorem gaugeInverse_eq_star (g : S → S → S → ℂˣ) (w : S → S → S → ℂ)
    (sq : ∀ a b x, conj (g a b x : ℂ) * (g a b x : ℂ) = w a b x)
    (adj : ∀ a b c d x y,
      conj (F a b c d x y) * w a b x * w x c d = G a b c d y x * w b c y * w a y d)
    (a b c d x y : S) :
    gaugeInverse g G a b c d y x = conj (gauge g F a b c d x y) := by
  have h := adj a b c d x y
  simp only [← sq] at h
  simp only [gaugeInverse,gauge,Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀]
  field_simp
  linear_combination -h

end FSymbol

namespace FusionMat.Coherent

variable {S : Type*} [Fintype S] [DecidableEq S]
    {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
    {e : S} {F G : S → S → S → S → S → S → ℂ} (h : Coherent N F G e)

/-- An inverse pair related by conjugate transpose carries a complete
C*-norm, with the original tensor product and the same duals. -/
@[instance_reducible] def unitary
    (r : letI := monoidalCategory N F G e h
         Nonempty (RigidCategory (Obj ℂ S)))
    (adj : ∀ a b c d x y, G a b c d y x = conj (F a b c d x y)) :
    UFC (Obj ℂ S) := by
  let f := h.fusion r
  let := AdmitsFusion.ofExisting ℂ (Obj ℂ S)
  let p := isUnitaryFusion N h adj (inferInstanceAs (AdmitsFusion ℂ (Obj ℂ S)))
  let := TensorCategory.IsUnitaryFusion.admitsCStarNorm (Obj ℂ S)
  exact { f with cstar := AdmitsCStarNorm.toCStarCategory _, unitaryMonoidal := p.toUnitaryMonoidalCategory }

/-- The vacuum conditions before a unital rescaling give the two
zigzags afterwards. Both coefficients change by the same factor. -/
theorem rigid_rescale (dual : S → S) (hd : Function.Involutive dual)
    (d : ∀ s, N s (dual s) e) (c : S → ℂ) (forward : ∀ s, c s * F s (dual s) s s e e = 1)
    (backward : ∀ s, c s * G (dual s) s (dual s) (dual s) e e = 1)
    {g : S → S → S → ℂˣ} (hg : UnitalGauge e g) :
    letI := monoidalCategory _ _ _ _ (h.rescale hg)
    Nonempty (RigidCategory (Obj ℂ S)) := by
  refine (h.rescale hg).rigid dual hd d
    (fun s => c s * (g (dual s) s e : ℂ) / (g s (dual s) e : ℂ)) ?_ ?_
  · intro s
    simp only [FSymbol.gauge,(hg s).1,(hg s).2,Units.val_mul,Units.val_inv_eq_inv_val,
      inv_one,mul_one]
    field_simp
    exact forward s
  · intro s
    simp only [gaugeInverse,(hg (dual s)).1,(hg (dual s)).2,Units.val_mul,Units.val_inv_eq_inv_val,
      inv_one,mul_one]
    field_simp
    exact backward s

/-- Number the simple objects of a unitary matrix model by the indices of
a prescribed fusion table. -/
def realizationOfTable {n : ℕ} {t : FusionTable n} {a d} (ht : t.Laws a d)
    (f : Fin n ≃ S) (tab : ∀ i j k, t i j k = if N (f i) (f j) (f k) then 1 else 0)
    (r : letI := monoidalCategory N F G e h
         Nonempty (RigidCategory (Obj ℂ S)))
    (adj : ∀ a b c d x y, G a b c d y x = conj (F a b c d x y)) :
    FusionTable.UnitaryRealization ht := by
  letI := h.unitary r adj
  letI := Abelian.hasFiniteBiproducts (C := Obj ℂ S)
  refine .ofTable ht (f.trans ((realization h).classes (realization_generates h))) ?_
  funext i j k
  rw [categoryTable,Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,
    (realization h).classes_multiplicity (realization_generates h)]
  exact (tab i j k).symm

end FusionMat.Coherent
