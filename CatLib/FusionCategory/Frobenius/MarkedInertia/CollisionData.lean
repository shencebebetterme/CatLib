/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:48:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RecordedInertia

/-! # The direction of an isolated cluster
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}

/-- The positions in the moving cluster are read after division by the
collision parameter. The other positions stay outside its center. -/
structure Cluster (A : Set (Fin n)) (v : Fin n → k) (s : k) : Prop where
  inside : InjOn v A
  outside : InjOn v Aᶜ
  away : ∀ i ∉ A, v i ≠ 0
  sum : s ≠ 0

def edgeTerm (A : Set (Fin n)) (v : Fin n → k) (i b : Fin n) : k :=
  if i ∈ A then (if b ∈ A then v i - v b else -v b)
  else (if b ∈ A then v i else v i - v b)

def terms (A : Set (Fin n)) (v : Fin n → k) (s : k) : Form n → k
  | none => 1
  | some none => s
  | some (some e) => edgeTerm A v e.val.1 e.val.2

theorem Cluster.nonzero (w : Cluster A v s) (b : Form n) : terms A v s b ≠ 0 := by
  rcases b with _|(_|⟨⟨i,b⟩,ne⟩)
  · exact one_ne_zero
  · exact w.sum
  change edgeTerm A v i b ≠ 0
  by_cases x : i ∈ A <;> by_cases y : b ∈ A <;> simp only [edgeTerm,x,y,ite_true,ite_false]
  · exact sub_ne_zero.mpr (fun e => ne (w.inside x y e))
  · exact neg_ne_zero.mpr (w.away b y)
  · exact w.away i x
  exact sub_ne_zero.mpr (fun e => ne (w.outside x y e))

/-- An actual complex value and its reduction through the chosen residue embedding. -/
def Reduces {V : ValuationSubring ℂ} (j : k →+* IsLocalRing.ResidueField V) (x : ℂ) (b : k) :=
  ∃ y : V, y.val = x ∧ IsLocalRing.residue V y = j b

theorem Reduces.const {x : ℂ} {b : k} (e : Reduces j x b) {α : Type} (t : Ultrafilter α) :
    Residual t V (fun _ _ => x) (j b) := by
  obtain ⟨y,rfl,d⟩ := e
  exact ⟨_,d,fun _ => tendsto_const_nhds⟩

theorem Reduces.sub {x y : ℂ} {b d : k} (e : Reduces j x b) (f : Reduces j y d) :
    Reduces j (x-y) (b-d) := by
  obtain ⟨u,rfl,p⟩ := e
  obtain ⟨v,rfl,q⟩ := f
  exact ⟨u-v,rfl,by rw [map_sub,p,q,map_sub]⟩

theorem contract_to {b : Space n} {γ : Path b b} {Z : Set (Form n)} {c : Form n → k}
    (F : Radius → I → Space n)
    (cont : Continuous (fun u : Radius × I => F u.1 u.2))
    (closed : ∀ r, F r 1 = F r 0) (eq : ∀ t, F initial t = γ t)
    (h : Specified towards V j (fun i => F (radius i)) Z c) : ShrinksTo V j Z c γ := by
  have paths : PathConnectedSpace Radius := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc (𝕜 := ℝ) _ _).isPathConnected ⟨1,initial.property⟩)
  let d (r : Radius) : Path (F r 0) (F r 0) :=
    ⟨⟨F r,cont.comp (continuous_const.prodMk continuous_id)⟩,rfl,closed r⟩
  refine ⟨ℕ,towards,fun j => F (radius j) 0,fun j => d (radius j),h,fun j => ?_⟩
  let a := PathConnectedSpace.somePath initial (radius j)
  let r : Path b (F (radius j) 0) :=
    { toFun t := F (a t) 0
      continuous_toFun := cont.comp (a.continuous.prodMk continuous_const)
      source' := by rw [a.source,eq,γ.source]
      target' := by rw [a.target] }
  let U : C(I × I,Space n) := ⟨fun s => F (a s.1) s.2,
    cont.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨r,U,fun _ => rfl,fun t => ?_,fun t => ?_,fun t => closed (a t)⟩
  · change F (a 1) t = F (radius j) t
    rw [a.target]
  change F (a 0) t = γ t
  rw [a.source,eq]


end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
