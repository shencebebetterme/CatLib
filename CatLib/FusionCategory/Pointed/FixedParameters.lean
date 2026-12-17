/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:53:21 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ParameterDifference
public import CatLib.GroupTheory.AssociatorCohomology

/-! # Injecting twisted fixed points into untwisted fixed points -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory GradedVec.SubgroupAlgebra SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P Q : SubgroupDatum h)
local notation "T" => TwistedGradedVec ω h
open MulAction
local notation "h₀" => trivialTwist k G

omit [Finite G] in
theorem class_zero_of_top (e : P.H = ⊤) : h.cohomologyClass = 0 := by
  rw [← cohomologyClass_one (trivialTwist k G),eq_comm,(trivialTwist k G).cohomologyClass_eq_iff]
  refine ⟨P.coeff,fun a b c => ?_⟩
  have mem (x : G) : x ∈ P.H := by rw [e]; exact Subgroup.mem_top _
  rw [associatorCoboundary,← mul_div_assoc,eq_div_iff_mul_eq',one_mul]
  exact (mul_comm _ _).trans (P.coeff_law (mem a) (mem b) (mem c))

def full : SubgroupDatum (trivialTwist k G) :=
  ⟨⊤,fun _ _ => 1,by intro a b c; simp⟩

variable [IsAlgClosed k] [CharZero k]

variable (h) in
/-- The injection preserves the subgroup. In particular any preimage of
the untwisted full subgroup trivializes the associator on all of G. -/
theorem fixed_embedding (x : G) :
    ∃ f : fixedBy (Based h) x → fixedBy (Based (trivialTwist k G)) x,
      Function.Injective f ∧
        ∀ b, (f b).val = (full (k := k) (G := G)).base → h.cohomologyClass = 0 := by
  let X := fixedBy (Based h) x
  let D (b : X) : SubgroupDatum h := b.val.out
  have val (b : X) : (D b).base = b.val := Quotient.out_eq _
  have fix (b : X) : x • (D b).base = (D b).base := by
    rw [val]; exact b.property
  let H (b : X) := (D b).H
  let ref (b : X) : X := (show H b ∈ Set.range H from ⟨b,rfl⟩).choose
  have support (b : X) : (D b).H = (D (ref b)).H :=
    (show H (ref b) = H b from (show H b ∈ Set.range H from ⟨b,rfl⟩).choose_spec).symm
  let R (b : X) := (D b).difference (D (ref b)) (support b)
  let f : X → fixedBy (Based (trivialTwist k G)) x := fun b =>
    ⟨(R b).base,difference_fixed _ _ (support b) (fix b) (fix (ref b))⟩
  refine ⟨f,?_,?_⟩
  · intro a b eq
    have z : (R a).base = (R b).base := congrArg Subtype.val eq
    have p : H a = H b := subgroup_of_iso (P := R a) (Q := R b) (((R a).base_eq_iff (R b)).mp z).some
    have r : ref a = ref b := by
      let pick (s : Set.range H) : X := s.property.choose
      exact congrArg pick (Subtype.ext p : (⟨H a,a,rfl⟩ : Set.range H) = ⟨H b,b,rfl⟩)
    have w : (D a).base = (D b).base := by
      apply difference_cancel _ _ (D (ref b)) ((support a).trans (congrArg H r)) (support b)
      dsimp only [R] at z
      simpa only [r] using z
    exact Subtype.ext ((val a).symm.trans (w.trans (val b)))
  · intro b eq
    exact (D b).class_zero_of_top (subgroup_of_iso (P := R b) (Q := full) (((R b).base_eq_iff full).mp eq).some)

theorem fixed_le (h : IsAssociatorCocycle ω) (x : G) :
    Nat.card (fixedBy (Based h) x) ≤ Nat.card (fixedBy (Based (trivialTwist k G)) x) := by
  obtain ⟨f,hf,_⟩ := fixed_embedding h x
  exact Nat.card_le_card_of_injective f hf

theorem fixed_one_lt (nz : h.cohomologyClass ≠ 0) :
    Nat.card (fixedBy (Based h) (1:G)) < Nat.card (fixedBy (Based (trivialTwist k G)) (1:G)) := by
  obtain ⟨f,hf,p⟩ := fixed_embedding h 1
  let := Fintype.ofFinite (Based h)
  let := Fintype.ofFinite (Based (trivialTwist k G))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f hf
  intro sur
  obtain ⟨b,e⟩ := sur ⟨full.base,one_smul _ _⟩
  exact nz (p b (congrArg Subtype.val e))

end CatLib.TwistedGradedVec.SubgroupDatum
