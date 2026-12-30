/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:25:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalExtension

/-! # Open subgroups and geometric inertia

Suppose two normalizations are related by an open embedding on the
Galois groups which identifies the sets of inertia elements. Passing
to the unramified quotients still gives an open embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R S : Type} [CommRing R] [CommRing S] {P : NormalExtension R}
  {Q : NormalExtension S} {D : R} {E : S} {f : Q.G →* P.G}

theorem conjugate_inertia {a b : P.G} (h : a ∈ P.inertia D) (e : IsConj a b) :
    b ∈ P.inertia D := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp e
  obtain ⟨L,F,y,nz,hy⟩ := h
  let u := y.comp (MulSemiringAction.toRingHom P.G P.S g⁻¹)
  refine ⟨L,F,u,?_,fun s => ?_⟩
  · change y (g⁻¹ • algebraMap R _ D) ≠ 0
    rw [P.base]
    exact nz
  change y (g⁻¹ • ((g*a*g⁻¹) • s)) = y (g⁻¹ • s)
  rw [mul_smul,mul_smul,inv_smul_smul,hy]

theorem relations_le {H : Subgroup P.G} (c : IsClosed (H : Set P.G))
    (i : P.inertia D ⊆ H) : P.relations D ≤ H := by
  apply Subgroup.topologicalClosure_minimal _ _ c
  change Subgroup.closure (Group.conjugatesOfSet (P.inertia D)) ≤ H
  rw [Subgroup.closure_le]
  intro b hb
  obtain ⟨a,ha,e⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  exact i (conjugate_inertia ha e)

theorem relations_map (c : Continuous f) (h : f '' Q.inertia E = P.inertia D) :
    (Q.relations E).map f = P.relations D := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    apply relations_le ((show IsClosed (P.relations D : Set P.G) from isClosed_closure).preimage c)
    intro b hb
    have a : f b ∈ P.inertia D := h ▸ Set.mem_image_of_mem f hb
    change f b ∈ P.relations D
    exact (QuotientGroup.eq_one_iff _).mp (P.unramified D _ a)
  have cl : IsClosed ((Q.relations E).map f : Set P.G) :=
    ((show IsClosed (Q.relations E : Set Q.G) from isClosed_closure).isCompact.image c).isClosed
  apply relations_le cl
  rw [← h]
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨b,(QuotientGroup.eq_one_iff _).mp (Q.unramified E b hb),rfl⟩

theorem open_embedding (c : Continuous f) (op : IsOpenMap f) (inj : Function.Injective f)
    (h : f '' Q.inertia E = P.inertia D) :
    ∃ j : Q.Fundamental E →* P.Fundamental D,
      Continuous j ∧ IsOpenMap j ∧ Function.Injective j ∧
      ∀ x, j (Q.project E x) = P.project D (f x) := by
  have r := relations_map c h
  have u : Q.Unramified E ((P.project D).comp f) := by
    intro g hg
    exact P.unramified D _ (h ▸ Set.mem_image_of_mem _ hg)
  obtain ⟨j,cj,e⟩ := u.factor ((P.continuous_project D).comp c)
  refine ⟨j,cj,?_,?_,e⟩
  · apply IsOpenMap.of_comp (Q.continuous_project E) (Q.surjective_project E)
    have eq : j ∘ Q.project E = P.project D ∘ f := funext e
    rw [eq]
    exact (show IsOpenMap (P.project D) from QuotientGroup.isOpenMap_coe).comp op
  apply (injective_iff_map_eq_one _).mpr
  intro y
  obtain ⟨x,rfl⟩ := Q.surjective_project E y
  rw [e,MonoidHom.comp_apply]
  intro hy
  have m : f x ∈ (Q.relations E).map f := r.symm ▸ (QuotientGroup.eq_one_iff _).mp hy
  obtain ⟨b,hb,eb⟩ := m
  exact (QuotientGroup.eq_one_iff _).mpr (inj eb ▸ hb)

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
