/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:48:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedSpans

/-! # Specializing vectors and operators in one coordinate system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J G : Type} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev Idx (V : Type) [AddCommGroup V] [Module ℂ V] := Fin (finrank ℂ V)
abbrev base (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] := finBasis ℂ V

def coord (i : Idx V) : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (base V).equivFun.toLinearMap
def entry (i j : Idx V) : End ℂ V →ₗ[ℂ] ℂ :=
  (coord i).comp (LinearMap.applyₗ (base V j))

theorem ext {u v : V} (h : ∀ i, coord i u = coord i v) : u = v :=
  (base V).equivFun.injective (funext h)

theorem op_ext {u v : End ℂ V} (h : ∀ i j, entry i j u = entry i j v) : u = v :=
  (base V).ext fun j => ext fun i => h i j

theorem entry_eq (i j : Idx V) (T : End ℂ V) :
    entry i j T = LinearMap.toMatrix (base V) (base V) T i j := by
  rw [LinearMap.toMatrix_apply]
  rfl

theorem coord_apply (i : Idx V) (T : End ℂ V) (v : V) :
    coord i (T v) = ∑ j, entry i j T * coord j v := by
  simp only [entry_eq]
  exact congrFun (LinearMap.toMatrix_mulVec_repr (base V) (base V) T v).symm i

theorem entry_mul (i j : Idx V) (T U : End ℂ V) :
    entry i j (T*U) = ∑ k, entry i k T * entry k j U := coord_apply i T (U (base V j))

theorem entry_one (i j : Idx V) : entry i j (1 : End ℂ V) = if i=j then 1 else 0 := by
  rw [entry_eq,LinearMap.toMatrix_one,Matrix.one_apply]

theorem trace_diag (T : End ℂ V) :
    LinearMap.trace ℂ V T = ∑ i, entry i i T := by
  simp only [entry_eq]
  exact LinearMap.trace_eq_matrix_trace _ (base V) T

def vec (s : Stage) (v : V) : V := (base V).equivFun.symm (fun i => atPoint s (coord i v))

def op (s : Stage) (T : End ℂ V) : End ℂ V :=
  Matrix.toLin (base V) (base V) (Matrix.of fun i j => atPoint s (entry i j T))

@[simp] theorem coord_vec (s : Stage) (v : V) (i : Idx V) :
    coord i (vec s v) = atPoint s (coord i v) :=
  congrFun ((base V).equivFun.apply_symm_apply (fun i => atPoint s (coord i v))) i

@[simp] theorem entry_op (s : Stage) (T : End ℂ V) (i j : Idx V) :
    entry i j (op s T) = atPoint s (entry i j T) := by
  rw [entry_eq,op,LinearMap.toMatrix_toLin]
  rfl

def Vectors (x : I → V) (X : Stage → I → V) : Prop :=
  ∀ i, Tracks (fun g => coord i (x g)) (fun s g => coord i (X s g))

def Operators (a : I → End ℂ V) (A : Stage → I → End ℂ V) : Prop :=
  ∀ i j, Tracks (fun g => entry i j (a g)) (fun s g => entry i j (A s g))

variable {x y : I → V} {X Y : Stage → I → V} {a b : I → End ℂ V}
    {A B : Stage → I → End ℂ V}

theorem Vectors.fixed (x : V) : Vectors (fun _ : I => x) (fun s _ => vec s x) := by
  intro i
  simp only [coord_vec]
  exact Tracks.scalar _

theorem Vectors.reindex (h : Vectors x X) (f : J → I) :
    Vectors (fun j => x (f j)) (fun s j => X s (f j)) := fun i => (h i).reindex f

theorem Operators.reindex (h : Operators a A) (f : J → I) :
    Operators (fun j => a (f j)) (fun s j => A s (f j)) := fun i j => (h i j).reindex f

theorem Vectors.add (h : Vectors x X) (k : Vectors y Y) :
    Vectors (fun g => x g + y g) (fun s g => X s g + Y s g) := by
  intro i
  simp only [map_add]
  exact (h i).add (k i)

theorem Vectors.sub (h : Vectors x X) (k : Vectors y Y) :
    Vectors (fun g => x g - y g) (fun s g => X s g - Y s g) := by
  intro i
  simp only [map_sub]
  exact (h i).sub (k i)

theorem Operators.act (h : Operators a A) (k : Vectors x X) :
    Vectors (fun g => a g (x g)) (fun s g => A s g (X s g)) := by
  intro i
  simp only [coord_apply]
  exact Tracks.sum _ fun j _ => (h i j).mul (k j)

theorem Operators.mul (h : Operators a A) (k : Operators b B) :
    Operators (fun g => a g * b g) (fun s g => A s g * B s g) := by
  intro i j
  simp only [entry_mul]
  exact Tracks.sum _ fun l _ => (h i l).mul (k l j)

theorem Operators.trace (h : Operators a A) :
    Tracks (fun g => LinearMap.trace ℂ V (a g)) (fun s g => LinearMap.trace ℂ V (A s g)) := by
  simp only [trace_diag]
  exact Tracks.sum _ fun i _ => h i i

theorem Vectors.same (h : Vectors x X) (k : Vectors y Y) (e : ∀ i, x i = y i) :
    ∀ᶠ s in atTop, ∀ i, X s i = Y s i := by
  filter_upwards [eventually_all.mpr fun j => (h j).same (k j) (fun i => by rw [e])] with s q
  exact fun i => ext fun j => q j i

theorem Operators.same (h : Operators a A) (k : Operators b B) (e : ∀ i, a i = b i) :
    ∀ᶠ s in atTop, ∀ i, A s i = B s i := by
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun l =>
    (h j l).same (k j l) (fun i => by rw [e])] with s q
  exact fun i => op_ext fun j l => q j l i

end CatLib.Frobenius.AlgebraicPoints
