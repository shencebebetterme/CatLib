/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:19:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteFullFaces
public import CatLib.FusionCategory.Frobenius.NumberFieldPentagon

/-! # All boundary subgroups and a single number field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

open Boundary groupCohomology Module Filter AlgebraicPoints

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V}

def OnFaces (b : cocycles₁ (Rep.of τ)) : Prop :=
  ∀ f : Face n, TrivialAlong b (f.branch r).subtype

omit [FiniteDimensional ℂ V] in
theorem OnFaces.fan (size : 5 ≤ n) {b : cocycles₁ (Rep.of τ)} (h : OnFaces b) :
    FanExact b := by
  intro i j hi ij jn
  let E : Finset ℕ := {n-(j+1),n-j,n-i,n}
  have card : E.card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_three)
  have full : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  obtain ⟨f,hf⟩ := exists_face (r := r) (Finset.Subset.refl (Finset.Icc 1 n))
    (by omega) E (by omega)
  obtain ⟨w,hw⟩ := h f
  have sol (a c : ℕ) (ha : 1 ≤ a) (ac : a < c) (hc : c ≤ n) (u : a ∈ E) (v : c ∈ E) :
      τ (projection r _ (between n a c)) w - w = b (projection r _ (between n a c)) := by
    let p : CutPair (Finset.Icc 1 n) :=
      ⟨(a,c),Finset.mem_Icc.mpr ⟨ha,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,hc⟩,ac⟩
    have e : reorder r 1 (projection r _ (between n a c)) ∈ f.branch r := hf p u v
    rw [reorder_one] at e
    exact hw ⟨_,e⟩
  exact ⟨w,sol (n-j) n (by omega) (by omega) le_rfl (by simp [E]) (by simp [E]),
    sol (n-(j+1)) (n-i) (by omega) (by omega) (by omega) (by simp [E]) (by simp [E])⟩

theorem specialized_faces (b : cocycles₁ (Rep.of τ)) :
    ∀ᶠ s in atTop, OnFaces (cocycle s b) ↔ OnFaces b := by
  have := ordered_fg r n
  obtain ⟨t,h⟩ := finite_faces (r := r) n
  filter_upwards [(eventually_all_finset t).mpr fun f _ =>
    AlgebraicPoints.along b (f.branch r).subtype] with s k
  exact ⟨fun z => h _ fun f m => (k f m).mp (z f),fun z => h _ fun f m => (k f m).mpr (z f)⟩

/-- Keep the joint restriction hypothesis on *every* reordering. -/
def NumberBoundary (n r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible →
      ¬ PeriodicComparison τ → ∀ b : cocycles₁ (Rep.of τ),
        NumberCocycle b → OnFaces b → H1π _ b = 0

theorem full_iff_numbers (hr : 0 < r) (size : 5 ≤ n) :
    FullTest n r ↔ NumberBoundary n r := by
  refine ⟨fun h V _ _ _ τ i _ b _ => h V τ i b,?_⟩
  intro h V _ _ _ τ i b hb
  by_contra ne
  have := ordered_fg r n
  obtain ⟨s,j,c,t,v⟩ := ((action_simple i).and ((number_cocycle b).and
    ((specialized_faces b).and (nonzero_class b)))).exists
  have ex := t.mpr hb
  apply v.mpr ne
  by_cases p : PeriodicComparison (action s τ)
  · have l : (action s τ).IsSemisimpleRepresentation := by
      rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
      have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) (action s τ).asModule := inferInstance
      infer_instance
    exact p.fan hr l _ (ex.fan size)
  exact h V _ j p _ c ex

theorem ordered_numbers_iff (hr : 0 < r) :
    (∀ n, OrderedBoundaryAt n r) ↔ (∀ n, 5 ≤ n → NumberBoundary n r) := by
  rw [ordered_iff]
  exact forall_congr' fun n => forall_congr' fun h => full_iff_numbers hr h

theorem remaining_numbers_iff (hr : 3 ≤ r) :
    (∀ n, 6 ≤ n → RemainingBoundary n r) ↔ (∀ n, 6 ≤ n → NumberBoundary n r) := by
  rw [remaining_iff hr]
  exact forall_congr' fun n => forall_congr' fun h => full_iff_numbers (by omega) (by omega)

end CatLib.Frobenius.Growth.Association.Blocks
