/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:34:56 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleFusion
public import CatLib.TensorCategory.Condensation.LocalCenter
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.CategoryTheory.Semisimple.EssentialImage
public import CatLib.FusionCategory.Center.SelfMonodromy

/-! # Reading a central scalar from restriction

If the restriction of a simple module is supported on a single twist
eigenvalue then the module is local. Its central lift to the category
of all modules has reciprocal self-channel monodromy.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Vafa.Balanced
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (t : BraidingTwist C)
    (ht : t.θ.hom.app A = 𝟙 A)

include ht in
theorem centralMonodromy_of_scalar (X : RightModules A) [Simple X] {z : k}
    (hz : t.θ.hom.app X.A = z • 𝟙 X.A) :
    letI := RightModules.fusion k A h
    HasCentralMonodromy X z⁻¹ := by
  let := h.1.1
  let m := RightModules.fusion k A h
  let := m.rigid
  let l := braidedFusion k A h
  let := l.rigid
  have a : IsLocalModule A X := by
    erw [isLocalModule_iff_twist_linear t ht,hz,MonoidalLinear.smul_whiskerRight,
      id_whiskerRight,Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]
  let M : LocalModules A := ⟨X,a⟩
  let : Simple ((IsLocalModule A).ι.obj M) := inferInstanceAs (Simple X)
  let : Simple M := simple_of_faithful_obj (IsLocalModule A).ι M
  let s := twist A t ht
  have e : (twistUnit k s (SimpleClass.of M) : k) = z := by
    apply smul_left_injective k (id_nonzero M)
    dsimp only
    erw [twist_of_simple k s M]
    apply (forget A).map_injective
    erw [Functor.map_smul,(forget A).map_id M]
    exact hz
  refine ⟨halfBraiding A M,fun f => ?_⟩
  let g : M ⟶ M ⊗ M := ObjectProperty.homMk f
  have eq := doubleBraiding_channel k s g
  rw [div_mul_eq_div_div,div_self',one_div,Units.val_inv_eq_inv_val,e] at eq
  exact congrArg (fun v : M ⟶ M ⊗ M => v.hom) eq

end CatLib.LocalModules
