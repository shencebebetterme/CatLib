/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:28:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.OrbitPeriod
public import CatLib.FusionCategory.Grading.SimpleStabilizer
public import CatLib.FusionCategory.Dimension.Join

/-! # Tensor translation on coprime orbits -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k

def translate (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D]
    [FusionCategory k D] [Fintype (SimpleClass D)] (g i : SimpleClass D) : SimpleClass D :=
  (fusionBasedRingData k).productIndex (fusionBasedRingData_isFusion k).2 g i

variable (k) in
theorem translate_occurs (g i : I) : (B).Occurs g i (translate k g i) :=
  (B).productIndex_spec (fusionBasedRingData_isFusion k).2 g i

variable (k) in
theorem translate_eq {g : I} (hg : IsTensorInvertible g.rep) {i j : I}
    (h : (B).Occurs g i j) : translate k g i = j := by
  let := hg.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
  have eq {a : I} (f : (B).Occurs g i a) : a = SimpleClass.of (g.rep ⊗ i.rep) := by
    obtain ⟨p,hp⟩ := (fusion_coeff_ne_zero_iff k _ _ _).mp f
    let := isIso_of_hom_simple hp
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso p⟩
  exact (eq (translate_occurs k g i)).trans (eq h).symm

end

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) k
attribute [local instance] fusionCategory
local notation "oneLabel" => fusionUnitClass (C := C) k

variable (k) in
theorem occurs_swap {a b i : I} (h : (B).Occurs a b i) : (B).Occurs b a i := by
  unfold PositiveBasis.Occurs PositiveBasis.coeff at *
  rwa [show (B).basis b * (B).basis a = (B).basis a * (B).basis b from fusionClassBasis_comm k b a]

theorem translate_intertwines (S : Sub) {g : I} (hg : IsTensorInvertible g.rep) :
    S.Intertwines (translate k g) := by
  intro a i j _ h
  obtain ⟨m,u,v⟩ := ((B).occurs_assoc g a i _).mpr ⟨j,h,translate_occurs k g j⟩
  obtain ⟨n,w,t⟩ := ((B).occurs_assoc a g i _).mp ⟨m,occurs_swap k u,v⟩
  rwa [translate_eq k hg w]

include nil in
theorem fixed_of_coprime_orbit (P Q : Sub) (cop : P.natOrder.Coprime Q.natOrder)
    {g : I} (hg : IsTensorInvertible g.rep) (gQ : Q.mem g) (i : I)
    (step : ∃ a, P.mem a ∧ (B).Occurs a i (translate k g i)) :
    translate k g i = i := by
  have a := orbit_period nil P _ (P.translate_intertwines hg) i step
  have b := orbit_period nil Q _ (Q.translate_intertwines hg) i ⟨g,gQ,translate_occurs k g i⟩
  have h := a.gcd b
  rw [cop.gcd_eq_one] at h
  exact h

include nil in
/-- If a constituent of i ⊗ i* has nontrivial projection to the pointed
factor Q, then a nonidentity element of Q stabilizes i. -/
theorem exists_fixed_of_mixed_square (P Q : Sub) (cop : P.natOrder.Coprime Q.natOrder)
    (pt : ∀ g, Q.mem g → IsTensorInvertible g.rep) {i x : I}
    (h : (B).Occurs i ((B).dual i) x) (mem : (P ⊔ Q).mem x) (out : ¬ P.mem x) :
    ∃ g, Q.mem g ∧ g ≠ oneLabel ∧ translate k g i = i := by
  obtain ⟨a,g,ha,hg,n⟩ := (P.mem_sup_iff_simple_product Q x).mp mem
  have u := (fusion_occurs_iff k a g x).mpr n.ne'
  refine ⟨g,hg,fun e => ?_,fixed_of_coprime_orbit nil P Q cop (pt g hg) hg i ?_⟩
  · rw [e] at u
    exact out (((B).occurs_unit_right (fusionClassBasis_unit k) _ _).mp u ▸ ha)
  · obtain ⟨b,v,w⟩ := ((B).occurs_assoc a g i i).mp
      ⟨x,u,((B).occurs_right_dual x i i).mpr h⟩
    exact ⟨(B).dual a,P.dual _ ha,by rw [translate_eq k (pt g hg) v]; exact ((B).occurs_left_dual ..).mp w⟩

include nil in
/-- Fixing one label forces translation to fix every label linked to it
by the product of the two factors. -/
theorem fixed_on_join_orbit (P Q : Sub) (cop : P.natOrder.Coprime Q.natOrder)
    (pt : ∀ b, Q.mem b → IsTensorInvertible b.rep) {g i j : I}
    (gQ : Q.mem g) (fix : translate k g i = i)
    {z : I} (hz : (P ⊔ Q).mem z) (link : (B).Occurs z i j) : translate k g j = j := by
  obtain ⟨a,b,ha,hb,n⟩ := (P.mem_sup_iff_simple_product Q z).mp hz
  obtain ⟨l,u,v⟩ := ((B).occurs_assoc a b i j).mp
    ⟨z,(fusion_occurs_iff k a b z).mpr n.ne',link⟩
  have t := Q.translate_intertwines (pt g gQ) hb u
  rw [fix] at t
  have eq := (translate_eq k (pt b hb) t).symm.trans (translate_eq k (pt b hb) u)
  have w := P.translate_intertwines (pt g gQ) ha v
  rw [eq] at w
  obtain ⟨c,hc,h⟩ := ((B).occurs_assoc a ((B).dual a) j _).mpr
    ⟨l,((B).occurs_left_dual ..).mp v,w⟩
  exact fixed_of_coprime_orbit nil P Q cop (pt g gQ) gQ j
    ⟨c,P.mul _ _ _ ha (P.dual _ ha) ((fusion_occurs_iff k _ _ _).mp hc),h⟩

end CatLib.ClosedSimpleClasses
