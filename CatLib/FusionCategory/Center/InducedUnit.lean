module

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.TraceUnit
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The support of the induced tensor unit

In an arbitrary rank, adjunction identifies the dimension of the endomorphism
algebra of the induced unit with the number of simple classes in the base.
A multiplicity-free induced unit decomposes over its support, and a twist
induced by a pivotal structure fixes every constituent.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib
open CatLib.FusionCenter CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The dimension of the central endomorphisms of I(1) equals the rank. -/
theorem inducedUnit_end_finrank :
    let U := centralInductionObj (C := C) ℂ (𝟙_ C)
    Module.finrank ℂ (U ⟶ U) = Fintype.card (SimpleClass C) := by
  intro U
  let A := 𝟙_ C
  let : Simple A := FusionCategory.simpleUnit ℂ
  let W (i : SimpleClass C) := (i.rep ⊗ A) ⊗ (i.repᘁ : C)
  let a := (inductionAdjunction (C := C) ℂ).2
  let e : (A ⟶ ⨁ W) ≃ₗ[ℂ] ((i : SimpleClass C) → A ⟶ W i) := {
    toFun := fun f i => f ≫ biproduct.π W i
    invFun := biproduct.lift
    left_inv := fun f => by ext; simp
    right_inv := fun f => by funext; simp
    map_add' := fun f g => by funext; simp
    map_smul' := fun r f => by funext; simp }
  have d (i : SimpleClass C) : Module.finrank ℂ (A ⟶ W i) = 1 := by
    let l := (tensorRightHomLinearEquiv ℂ A i.rep (i.repᘁ) (i.rep ⊗ A)).symm ≪≫ₗ
      Linear.homCongr ℂ (λ_ i.rep) (ρ_ i.rep)
    exact l.finrank_eq.trans (by simp [simpleClass_hom_finrank])
  calc
    _ = Module.finrank ℂ ((⨁ W) ⟶ A) := (adjointHomLinearEquiv ℂ a U A).finrank_eq
    _ = Module.finrank ℂ (A ⟶ ⨁ W) := (simple_hom_finrank_swap ℂ A (⨁ W)).symm
    _ = _ := by rw [e.finrank_eq, Module.finrank_pi_fintype]; simp [d]

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The support of I(1) in the simple basis of the center. -/
def inducedUnitSupport : Finset (SimpleClass (Center C)) :=
  Finset.univ.filter fun b => Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) ≠ 0

/-- A multiplicity-free induced unit is the biproduct of its support. -/
theorem inducedUnit_decomposition_of_multiplicities
    (hm : ∀ b : SimpleClass (Center C), Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ (𝟙_ C)) =
      if b ∈ inducedUnitSupport then 1 else 0) :
    ∃ n, ∃ b : Fin n ≃ ↥(inducedUnitSupport (C := C)),
      Nonempty (centralInductionObj ℂ (𝟙_ C) ≅ ⨁ fun j : Fin n => (b j).1.rep) := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition ℂ U
  let fiber (b : SimpleClass (Center C)) := Finset.univ.filter fun j => v j = b
  have card (b : SimpleClass (Center C)) : (fiber b).card = if b ∈ inducedUnitSupport then 1 else 0 := by
    rw [← hm b]
    have count := hom_finrank_map_of_decomposition ℂ e (𝟭 (Center C)) b.rep
    change Module.finrank ℂ (b.rep ⟶ U) = ∑ j, Module.finrank ℂ (b.rep ⟶ (v j).rep) at count
    rw [count]
    simp [simpleClass_hom_finrank, eq_comm, fiber, Finset.sum_boole]
  have image (j : Fin n) : v j ∈ inducedUnitSupport := by
    have pos : 0 < (fiber (v j)).card := Finset.card_pos.mpr ⟨j, by simp [fiber]⟩
    by_contra h
    simp [card, h] at pos
  let f (j : Fin n) : ↥(inducedUnitSupport (C := C)) := ⟨v j, image j⟩
  have inj : Function.Injective f := by
    intro j l h
    have eq : v j = v l := congrArg Subtype.val h
    apply (Finset.card_le_one_iff (s := fiber (v l))).mp (by simp [card, image])
    · simp [fiber, eq]
    · simp [fiber]
  have sur : Function.Surjective f := by
    intro b
    have pos : 0 < (fiber b.1).card := by simp [card, b.2]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp pos
    exact ⟨j, Subtype.ext (Finset.mem_filter.mp hj).2⟩
  exact ⟨n, Equiv.ofBijective f ⟨inj, sur⟩, ⟨e⟩⟩

/-- Every constituent of I(1) has twist one. -/
theorem inducedUnitSupport_twist (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (b : SimpleClass (Center C)) (hb : b ∈ inducedUnitSupport) :
    twistScalar ℂ r b = 1 := by
  exact twistScalar_eq_one_of_occurs ℂ r _ (twist_induced_unit p r.toBraidingTwist ht (inductionAdjunction (C := C) ℂ).2) b
    (Finset.mem_filter.mp hb).2

end CatLib
