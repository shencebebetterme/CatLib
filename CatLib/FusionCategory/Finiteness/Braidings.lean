/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:52:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.Finiteness
public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Basic

/-! # Finitely many braidings and ribbon structures

For a simple `X`, any isomorphism between two lifts to `Z(C)` is scalar
on `X`, hence the two half-braidings agree. Simplicity of the lifts
and finiteness of the simple classes in `Z(C)` suffice, in arbitrary
characteristic. Ribbon structures are then controlled by `Aut⊗(𝟭 C)`.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §2, and
EGNO, *Tensor Categories*, Remark 8.10.16 and its correction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The central class of a half-braiding on a simple object `X`. -/
def halfBraidingClass {X : C} [Simple X] (b : HalfBraiding X) : SimpleClass (Center C) := by
  let Z : Center C := ⟨X,b⟩
  let : Simple ((Center.forget C).obj Z) := inferInstanceAs (Simple X)
  let : Simple Z := (Center.forget C).simple_of_simple_obj Z
  exact SimpleClass.of Z

include k

/-- A half-braiding on a simple object is determined by its central class. -/
theorem halfBraidingClass_injective (X : C) [Simple X] :
    Function.Injective (halfBraidingClass k (X := X)) := by
  intro b c h
  let Z (a : HalfBraiding X) : Center C := ⟨X,a⟩
  let : ∀ a, Simple (Z a) := fun a => by
    let : Simple ((Center.forget C).obj (Z a)) := inferInstanceAs (Simple X)
    exact (Center.forget C).simple_of_simple_obj _
  obtain ⟨e⟩ : Nonempty (Z b ≅ Z c) := SimpleClass.of_eq_iff.mp h
  let f : X ⟶ X := e.hom.f
  have nz : f ≠ 0 := by
    intro z
    have eq : f ≫ e.inv.f = 𝟙 X := ((Center.forget C).mapIso e).hom_inv_id
    exact id_nonzero X (eq.symm.trans (by rw [z,zero_comp]))
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id k f
  have an : a ≠ 0 := by rintro rfl; exact nz (ha.symm.trans (zero_smul _ _))
  have eq : b.β = c.β := by
    funext Y
    apply Iso.ext
    apply smul_right_injective _ an
    have comm : f ▷ Y ≫ (c.β Y).hom = (b.β Y).hom ≫ Y ◁ f := e.hom.comm Y
    simpa only [← ha,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp,Linear.comp_smul,id_whiskerRight,whiskerLeft_id,Category.id_comp,
      Category.comp_id] using comm.symm
  cases b
  cases c
  congr

/-- There are finitely many half-braidings on each fixed simple object. -/
theorem finite_halfBraidings (X : C) [Simple X] : Finite (HalfBraiding X) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FusionCenter.finite_center_simples k (C := C)
  exact Finite.of_injective _ (halfBraidingClass_injective k X)

omit [IsAlgClosed k] in
/-- A braiding is determined by its restriction to `Sᵢ ⊗ -` for all simples `Sᵢ`. -/
theorem braiding_ext_simples (b c : BraidedCategory C)
    (h : ∀ i : SimpleClass C, (@Center.ofBraidedObj C _ _ b i.rep).2 =
      (@Center.ofBraidedObj C _ _ c i.rep).2) : b = c := by
  have eq : @BraidedCategory.braiding C _ _ b = @BraidedCategory.braiding C _ _ c := by
    funext X Y
    apply Iso.ext
    apply Semisimple.map_ext_simple (tensorRight Y) (IsMultifusionCategory.semisimple (k := k) X)
    intro i f
    have hi : @BraidedCategory.braiding C _ _ b i.rep Y =
        @BraidedCategory.braiding C _ _ c i.rep Y :=
      congrArg (fun z : HalfBraiding i.rep => z.β Y) (h i)
    exact (@BraidedCategory.braiding_naturality_left C _ _ b _ _ f Y).trans
      (by rw [hi]; exact (@BraidedCategory.braiding_naturality_left C _ _ c _ _ f Y).symm)
  cases b
  cases c
  congr

/-- Finiteness of the actual braiding structures on a fixed fusion category. -/
theorem finite_braidings (C : Type*) [Category* C] [FusionCategory k C] :
    Finite (BraidedCategory C) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let : ∀ i : SimpleClass C, Finite (HalfBraiding i.rep) := fun i => finite_halfBraidings k i.rep
  let lift (b : BraidedCategory C) (i : SimpleClass C) : HalfBraiding i.rep :=
    (@Center.ofBraidedObj C _ _ b i.rep).2
  exact Finite.of_injective lift fun b c e => braiding_ext_simples k b c (congrFun e)

/-- The twisted central unit detects every component of a tensor automorphism. -/
theorem finite_tensorIdentityAut (C : Type*) [Category* C] [FusionCategory k C] :
    Finite (TensorIdentityAut C) := by
  let := FusionCategory.simpleUnit (C := C) k
  let := finite_halfBraidings k (𝟙_ C)
  let f (s : TensorIdentityAut C) : HalfBraiding (𝟙_ C) := s.centralUnit.2
  apply Finite.of_injective f
  intro s t h
  apply TensorIdentityAut.ext
  intro X
  have eq : (𝟙_ C) ◁ s.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv =
      (𝟙_ C) ◁ t.app X ≫ (λ_ X).hom ≫ (ρ_ X).inv :=
    congrArg (fun z : HalfBraiding (𝟙_ C) => (z.β X).hom) h
  apply (cancel_epi (λ_ X).hom).mp
  simpa using eq

/-- For a fixed braiding, the ribbon torsor is finite, possibly empty. -/
theorem finite_ribbonStructures (C : Type*) [Category* C] [FusionCategory k C]
    [BraidedCategory C] : Finite (RibbonStructure C) := by
  cases isEmpty_or_nonempty (RibbonStructure C) with
  | inl h => exact inferInstance
  | inr h =>
    let := finite_tensorIdentityAut k C
    let f : ↥(RibbonStructure.involutiveTensorAut C) → TensorIdentityAut C :=
      fun a => ⟨a.val,a.property.1⟩
    let := Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun x : TensorIdentityAut C => x.val) e))
    exact Finite.of_equiv _ (RibbonStructure.parameterize h.some)

end CatLib
