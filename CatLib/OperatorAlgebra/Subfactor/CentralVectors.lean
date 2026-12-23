/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:41:25 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Compatible
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Idempotents

/-! # Finite dimensionality of central vectors in a projective bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open CategoryTheory Category ModuleEilenbergWatts MonoidalCategory
open scoped ModuleCat Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M] (P : Inclusion N M)

theorem Frame.trace_nonneg {U : ModuleCat.{0} N} (D : Frame U) (p : U ⟶ U)
    (h : p ≫ p = p) : 0 ≤ (trace P D p).re := by
  let : PartialOrder N := CStarAlgebra.spectralOrder N
  let : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N
  obtain ⟨V,i,r,e,w⟩ := IsIdempotentComplete.idempotents_split U p h
  obtain ⟨E,t⟩ := (Basis.ofRetract D (X := V) ⟨i,r,e⟩).orthogonalize
  rw [← w,cyclic P D E,e]
  by_cases z : 𝟙 V = 0
  · simp [z,trace,value]
  exact (t.positive P E z).le

theorem Frame.trace_sub {U : ModuleCat.{0} N} (D : Frame U) (p q : U ⟶ U) :
    trace P D (p - q) = trace P D p - trace P D q := by
  simp [trace,value,Preadditive.sub_comp,Preadditive.comp_sub,Finset.sum_sub_distrib]

namespace Compatible
variable {X : CentralBimodule ℂ N} {D : Frame X.V} (d : Compatible X D)
local notation "O" => 𝟙_ (CentralBimodule ℂ N)

include P d in
theorem split {v : O ⟶ X} (h : v ≠ 0) : ∃ w : X ⟶ O, v ≫ w = 𝟙 _ := by
  obtain ⟨g,t⟩ := (Compatible.unit N).adjoint d v
  obtain ⟨c,e⟩ := P.unit_scalar.surjective (End.of (v ≫ g))
  have a : c • 𝟙 O = v ≫ g := by
    rw [Algebra.algebraMap_eq_smul_one] at e
    exact congrArg End.asHom e
  have z : c ≠ 0 := by
    intro hc
    rw [hc,zero_smul] at a
    exact h (CentralBimodule.hom_ext (t.eq_zero P (congrArg CentralBimodule.Hom.hom a.symm)))
  exact ⟨c⁻¹ • g,by rw [Linear.comp_smul,← a,inv_smul_smul₀ z]⟩

include d in
theorem span (n : ℕ) (p : X ⟶ X) (hp : p ≫ p = p)
    (bound : (Frame.trace P D p.hom).re < n) :
    ∃ s : Finset (O ⟶ X), s.card ≤ (Frame.trace P D p.hom).re ∧
      ∀ f : O ⟶ X, f ≫ p ∈ Submodule.span ℂ (s : Set (O ⟶ X)) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at bound
    exact False.elim (bound.not_ge (D.trace_nonneg P p.hom (congrArg CentralBimodule.Hom.hom hp)))
  | succ n ih =>
    by_cases h : ∀ f : O ⟶ X, f ≫ p = 0
    · refine ⟨∅,?_,fun f => h f ▸ by simp⟩
      simpa using D.trace_nonneg P p.hom (congrArg CentralBimodule.Hom.hom hp)
    push Not at h
    obtain ⟨f,h⟩ := h
    let v := f ≫ p
    have vp : v ≫ p = v := by rw [show v = f ≫ p from rfl,assoc,hp]
    obtain ⟨w,e⟩ := d.split P h
    have vw : v ≫ w = 𝟙 O := e
    let q := p ≫ w ≫ v
    have pq : p ≫ q = q := by unfold q; rw [← assoc,hp]
    have qp : q ≫ p = q := by unfold q; rw [assoc,assoc,vp]
    have qq : q ≫ q = q := by
      unfold q
      rw [assoc,assoc,← assoc v,vp,← assoc v,vw,id_comp]
    have pp : (p - q) ≫ (p - q) = p - q := by
      rw [Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.comp_sub,hp,pq,qp,qq,sub_self,sub_zero]
    have tr : (Frame.trace P D q.hom).re = 1 := by
      have eq : v ≫ (p ≫ w) = 𝟙 O := by rw [← assoc,vp,vw]
      unfold q
      rw [← assoc,CentralBimodule.comp_hom,Frame.cyclic P D (Frame.unit N)]
      change (Frame.trace P (Frame.unit N) (v ≫ p ≫ w).hom).re = _
      rw [eq]
      exact Frame.unit_dim P
    obtain ⟨s,cs,hs⟩ := ih (p-q) pp (by
      change (Frame.trace P D (p.hom - q.hom)).re < _
      rw [Frame.trace_sub,Complex.sub_re,tr]
      push_cast at bound
      linarith)
    refine ⟨insert v s,?_,fun u => ?_⟩
    · change (s.card : ℝ) ≤ (Frame.trace P D (p.hom - q.hom)).re at cs
      rw [Frame.trace_sub,Complex.sub_re,tr] at cs
      have c : ((insert v s).card : ℝ) ≤ s.card + (1:ℝ) := by
        exact_mod_cast Finset.card_insert_le v s
      linarith
    rw [Finset.coe_insert]
    have a := Submodule.span_mono (R:=ℂ) (Set.subset_insert v (s : Set (O ⟶ X))) (hs u)
    obtain ⟨c,hc⟩ := P.unit_scalar.surjective (End.of (u ≫ p ≫ w))
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have eu : u ≫ p ≫ w = c • 𝟙 O := congrArg End.asHom hc.symm
    have b : u ≫ q = c • v := by
      unfold q
      rw [← assoc p,← assoc u,eu,Linear.smul_comp,id_comp]
    rw [Preadditive.comp_sub,b] at a
    have m := Submodule.add_mem _ a (Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_insert v _)))
    simpa only [sub_add_cancel] using m

include d P in
theorem finite : FiniteDimensional ℂ (O ⟶ X) := by
  obtain ⟨n,h⟩ := exists_nat_gt (Frame.dim P D)
  obtain ⟨s,_,hs⟩ := d.span P n (𝟙 X) (id_comp _) h
  exact ⟨s,eq_top_iff.mpr fun f _ => by simpa using hs f⟩

include d in
theorem bound : (Module.finrank ℂ (O ⟶ X) : ℝ) ≤ Frame.dim P D := by
  obtain ⟨n,h⟩ := exists_nat_gt (Frame.dim P D)
  obtain ⟨s,c,hs⟩ := d.span P n (𝟙 X) (id_comp _) h
  have e : Submodule.span ℂ (s : Set (O ⟶ X)) = ⊤ :=
    eq_top_iff.mpr fun f _ => by simpa using hs f
  have b : Module.finrank ℂ (Submodule.span ℂ (s : Set (O ⟶ X))) ≤ s.card :=
    finrank_span_finset_le_card s
  rw [e,finrank_top] at b
  exact le_trans (Nat.cast_le.mpr b) c

end Compatible
end CatLib.Subfactor
