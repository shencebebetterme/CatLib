/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:46:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlgebraicPoints

/-! # Uniform specialization of scalar families -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {I J K : Type} {x y : I → ℂ} {X Y : Stage → I → ℂ}

/-- All entries use a single coefficient algebra, even when `I` is
infinite. The equality is required on the entire family at each
sufficiently large stage. -/
structure Tracks (x : I → ℂ) (X : Stage → I → ℂ) : Prop where
  mem : ∀ᶠ s in atTop, ∀ i, x i ∈ ring s
  eq : ∀ᶠ s in atTop, ∀ i, atPoint s (x i) = X s i

namespace Tracks

theorem of_finite [Finite I] (x : I → ℂ) : Tracks x (fun s i => atPoint s (x i)) :=
  ⟨eventually_all.mpr fun i => eventually_mem (x i),Eventually.of_forall fun _ _ => rfl⟩

theorem scalar (a : ℂ) : Tracks (fun _ : I => a) (fun s _ => atPoint s a) :=
  ⟨(eventually_mem a).mono fun _ h _ => h,Eventually.of_forall fun _ _ => rfl⟩

theorem zero : Tracks (fun _ : I => 0) (fun _ _ => 0) :=
  ⟨Eventually.of_forall fun _ _ => zero_mem _,Eventually.of_forall fun _ _ => eval_zero _⟩

theorem one : Tracks (fun _ : I => 1) (fun _ _ => 1) :=
  ⟨Eventually.of_forall fun _ _ => one_mem _,Eventually.of_forall fun _ _ => eval_one _⟩

theorem reindex (h : Tracks x X) (f : J → I) :
    Tracks (fun j => x (f j)) (fun s j => X s (f j)) :=
  ⟨h.mem.mono fun _ a j => a (f j),h.eq.mono fun _ a j => a (f j)⟩

theorem congr (h : Tracks x X) (a : ∀ i, x i = y i)
    (b : ∀ s i, X s i = Y s i) : Tracks y Y := by
  rw [← funext a,← funext fun s => funext (b s)]
  exact h

theorem same (h : Tracks x X) (k : Tracks y Y) (a : ∀ i, x i = y i) :
    ∀ᶠ s in atTop, ∀ i, X s i = Y s i := by
  filter_upwards [h.eq,k.eq] with s u v
  intro i
  rw [← u i,← v i,a i]

theorem add (h : Tracks x X) (k : Tracks y Y) :
    Tracks (fun i => x i + y i) (fun s i => X s i + Y s i) := by
  constructor
  · filter_upwards [h.mem,k.mem] with _ u v
    exact fun i => add_mem (u i) (v i)
  filter_upwards [h.mem,k.mem,h.eq,k.eq] with _ u v p q
  exact fun i => by rw [eval_add (u i) (v i),p i,q i]

theorem sub (h : Tracks x X) (k : Tracks y Y) :
    Tracks (fun i => x i - y i) (fun s i => X s i - Y s i) := by
  constructor
  · filter_upwards [h.mem,k.mem] with _ u v
    exact fun i => sub_mem (u i) (v i)
  filter_upwards [h.mem,k.mem,h.eq,k.eq] with _ u v p q
  exact fun i => by rw [eval_sub (u i) (v i),p i,q i]

theorem mul (h : Tracks x X) (k : Tracks y Y) :
    Tracks (fun i => x i * y i) (fun s i => X s i * Y s i) := by
  constructor
  · filter_upwards [h.mem,k.mem] with _ u v
    exact fun i => mul_mem (u i) (v i)
  filter_upwards [h.mem,k.mem,h.eq,k.eq] with _ u v p q
  exact fun i => by rw [eval_mul (u i) (v i),p i,q i]

theorem sum {a : J → I → ℂ} {A : Stage → J → I → ℂ} (l : Finset J)
    (h : ∀ j ∈ l, Tracks (a j) (fun s => A s j)) :
    Tracks (fun i => ∑ j ∈ l, a j i) (fun s i => ∑ j ∈ l, A s j i) := by
  have m := eventually_all_finset l |>.mpr fun j hj => (h j hj).mem
  constructor
  · filter_upwards [m] with _ u
    intro i
    exact Subalgebra.sum_mem _ fun j hj => u j hj i
  filter_upwards [m, (eventually_all_finset l).mpr fun j hj => (h j hj).eq] with s u v
  intro i
  rw [eval_sum (fun j hj => u j hj i)]
  exact Finset.sum_congr rfl fun j hj => v j hj i

theorem assemble [Finite J] {a : J → I → ℂ} {A : Stage → J → I → ℂ}
    (h : ∀ j, Tracks (a j) (fun s => A s j)) :
    Tracks (fun v : J × I => a v.1 v.2) (fun s v => A s v.1 v.2) := by
  constructor
  · filter_upwards [eventually_all.mpr fun j => (h j).mem] with _ u
    exact fun v => u _ _
  filter_upwards [eventually_all.mpr fun j => (h j).eq] with _ u
  exact fun v => u _ _

end Tracks

end CatLib.Frobenius.AlgebraicPoints
