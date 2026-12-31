/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:54:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedIrreducibility
public import CatLib.FusionCategory.Frobenius.ExceptionalCharacters

/-! # Reducing the fan criterion to cocycles over number fields -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

open Sphere Growth Growth.Association External groupCohomology
variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (Ordered r n) V}

omit [FiniteDimensional ℂ V] in
/-- At each of the finitely many pairs we may use a different vector. -/
theorem fan_exact (b : cocycles₁ (Rep.of τ)) :
    FanExact b ↔ ∀ i j : Fin n, 0 < i.val → i.val < j.val → j.val+1 < n →
      ExactAt b (fun a : Bool =>
        if a then meridian r n 0 j.val else meridian r n i.val (j.val+1)) := by
  constructor
  · intro h i j hi ij jn
    obtain ⟨x,u,v⟩ := h _ _ hi ij jn
    exact ⟨x,fun a => by cases a <;> assumption⟩
  intro h i j hi ij jn
  obtain ⟨v,u⟩ := h ⟨i,by omega⟩ ⟨j,by omega⟩ hi ij jn
  exact ⟨v,u true,u false⟩

theorem specialized_fan (b : cocycles₁ (Rep.of τ)) :
    ∀ᶠ s in atTop, FanExact (cocycle s b) ↔ FanExact b := by
  have := ordered_fg r n
  filter_upwards [eventually_all.mpr fun i : Fin n => eventually_all.mpr fun j : Fin n =>
    exact_at b (fun a : Bool =>
      if a then meridian r n 0 j.val else meridian r n i.val (j.val+1))] with s k
  rw [fan_exact,fan_exact]
  exact forall_congr' fun i => forall_congr' fun j => by rw [k i j]

theorem specialized_failure (b : cocycles₁ (Rep.of τ)) (h : FanExact b)
    (ne : H1π _ b ≠ 0) (irr : τ.IsIrreducible) :
    ∀ᶠ s in atTop, (action s τ).IsIrreducible ∧ NumberCocycle (cocycle s b) ∧
      FanExact (cocycle s b) ∧ H1π _ (cocycle s b) ≠ 0 := by
  have := ordered_fg r n
  filter_upwards [action_simple irr,number_cocycle b,specialized_fan b,nonzero_class b] with s i c t v
  exact ⟨i,c,t.mpr h,v.mpr ne⟩

/-- Only the representations and cocycles violating the arithmetic return
criterion need to be tested. Each pair of data has one coefficient field. -/
def NumberFans (n r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible →
      ¬ PeriodicComparison τ → ∀ b : cocycles₁ (Rep.of τ),
        NumberCocycle b → FanExact b → H1π _ b = 0

theorem number_fans_iff (a : WeightedOrdered r n) (hr : 0 < r) :
    NumberFans n r ↔ ExceptionalFans n r := by
  rw [exceptional_fans_iff a hr]
  refine ⟨?_,fun k V _ _ _ τ i h b _ => k V τ i h b⟩
  intro k V _ _ _ τ i _ b hb
  by_contra bad
  obtain ⟨s,j,c,e,t⟩ := (specialized_failure b hb bad i).exists
  apply t
  by_cases p : PeriodicComparison (action s τ)
  · have l : (action s τ).IsSemisimpleRepresentation := by
      rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
      have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) (action s τ).asModule := inferInstance
      infer_instance
    exact p.fan hr l _ e
  exact k V _ j p _ c e

theorem remaining_of_numbers (a : ∀ m, 6 ≤ m → m ≤ n → WeightedOrdered r m)
    (hr : 0 < r) (h : ∀ m, 6 ≤ m → m ≤ n → NumberFans m r) :
    RemainingBoundary n r :=
  remaining_of_exceptional a hr (fun m k t => (number_fans_iff (a m k t) hr).mp (h m k t))

end CatLib.Frobenius.AlgebraicPoints
