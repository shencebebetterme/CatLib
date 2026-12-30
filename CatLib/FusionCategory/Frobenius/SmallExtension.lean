/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:11:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnramifiedQuotient
public import CatLib.FusionCategory.Frobenius.TorsionCover

/-! # An arithmetic cover with small geometric monodromy

Find one open normal subgroup for the coefficients and the
extension defined by a cocycle. Keep the specified unramified
inertia in this subgroup and kill inertia of bounded order.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set

variable {A B V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {j : B →* A} {ρ : Representation ℂ A V} {S : Set A}

theorem PlaceContinuous.near_open [FiniteDimensional ℂ V] {α : Representation ℂ B V}
    (c : PlaceContinuous κ.toRingHom α) :
    IsOpen {g | nearOne (matrixPlace V κ (α g))} ∧ nearOne (matrixPlace V κ (α 1)) := by
  refine ⟨nearOne_open.preimage (adicMatrices.cont (κ := κ) c),?_⟩
  rw [map_one,map_one]
  intro i k
  simp

variable [CompactSpace B] [IsTopologicalGroup B] [T2Space B] [TotallyDisconnectedSpace B]
  [CompactSpace A] [IsTopologicalGroup A] [T2Space A] [TotallyDisconnectedSpace A]

omit [T2Space B] [TotallyDisconnectedSpace B] in
theorem NormalInclusion.arithmetic_cover (N : NormalInclusion j)
    (geom : S ⊆ j.range) (stable : ∀ x ∈ S, ∀ a, a*x*a⁻¹ ∈ S)
    {U : Set B} (o : IsOpen U) (u : 1 ∈ U)
    (sat : ∀ g ∈ U, ∀ b ∈ (Subgroup.normalClosure (j ⁻¹' S)).topologicalClosure, g*b ∈ U) :
    ∃ H : OpenNormalSubgroup A, S ⊆ H ∧ ∀ g, j g ∈ H → g ∈ U := by
  obtain ⟨W,w,eq⟩ := (N.continuous.isClosedEmbedding N.injective).isInducing.isOpen_iff.mp o
  have m : 1 ∈ W := by
    rw [← map_one j]
    exact (show 1 ∈ j ⁻¹' W from eq.symm ▸ u)
  obtain ⟨H,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w m
  let R := (Subgroup.normalClosure S).topologicalClosure
  have : R.Normal := Subgroup.is_normal_topologicalClosure _
  let L : OpenNormalSubgroup A :=
    ⟨⟨H.toSubgroup ⊔ R,Subgroup.isOpen_mono le_sup_left H.isOpen⟩,inferInstance⟩
  have h : j.range.Normal := N.normal
  have inc : R ≤ j.range := Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal geom) (isCompact_range N.continuous).isClosed
  refine ⟨L,fun x hx => (show R ≤ L.toSubgroup from le_sup_right)
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hx)),?_⟩
  intro g hg
  obtain ⟨x,hx,y,hy,e⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show j g ∈ H.toSubgroup ⊔ R from hg)
  obtain ⟨b,rfl⟩ := inc hy
  have k : g*b⁻¹ ∈ U := by
    rw [← eq,mem_preimage,map_mul,map_inv,← e,mul_inv_cancel_right]
    exact sub hx
  simpa only [inv_mul_cancel_right] using
    sat _ k b (N.geometric_kernel geom stable hy)

variable [FiniteDimensional ℂ V] {r : ℕ}
local notation "β" => pull ρ j

theorem NormalInclusion.small_extension (N : NormalInclusion j) (P : InvariantForm ρ)
    (z : adicCocycles κ.toRingHom β) (hr : 0 < r) (c : PlaceContinuous κ.toRingHom ρ)
    (geom : S ⊆ j.range) (stable : ∀ x ∈ S, ∀ a, a*x*a⁻¹ ∈ S)
    (kill : ∀ g, j g ∈ S → β g = 1 ∧ eval g z = 0) :
    ∃ H : OpenNormalSubgroup A, S ⊆ H ∧ ∀ g, j g ∈ H →
      nearOne (matrixPlace V κ (β g)) ∧
      nearOne (matrixPlace (V × ℂ) κ ((P.pullForm j).extension z g)) ∧
      (β (g^r) = 1 → β g = 1) := by
  let E := (P.pullForm j).extension z
  have d : PlaceContinuous κ.toRingHom β := c.comp N.continuous
  have e : PlaceContinuous κ.toRingHom E := (P.pullForm j).continuous_extension z d
  obtain ⟨T,tk,det⟩ := d.torsion_cover hr
  obtain ⟨u,b⟩ := d.near_open
  obtain ⟨v,a⟩ := e.near_open
  have k : (Subgroup.normalClosure (j ⁻¹' S)).topologicalClosure ≤ (β).ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
      (fun g m => (kill g m).1)) (d.closed_equal (.const 1))
  have l : (Subgroup.normalClosure (j ⁻¹' S)).topologicalClosure ≤ E.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
      (fun g m => (P.pullForm j).extension_trivial z (kill g m).1 (kill g m).2))
      (e.closed_equal (.const 1))
  obtain ⟨H,incl,s⟩ := N.arithmetic_cover geom stable (u.inter (v.inter T.isOpen))
    ⟨b,a,T.one_mem⟩ (by
      rintro g ⟨g₁,g₂,g₃⟩ x m
      have t : β x = 1 := k m
      have t' : E x = 1 := l m
      refine ⟨?_,?_,T.toSubgroup.mul_mem g₃ (tk x t)⟩
      · simp only [mem_ofPred_eq,map_mul,t,mul_one]
        exact g₁
      simp only [mem_ofPred_eq,map_mul,t',mul_one]
      exact g₂)
  exact ⟨H,incl,fun g m => ⟨(s g m).1,(s g m).2.1,det g (s g m).2.2⟩⟩

end CatLib.Frobenius.External.Companion
