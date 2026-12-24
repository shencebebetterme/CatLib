/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:04:35 +08:00
-/
module

public import CatLib.Modular.LocalHigherCharge
public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.FusionCategory.ModularHeight.Row

/-! # Simple currents supported on a connected étale algebra -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules.Pointed
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "B" => branchMatrix A
local notation "b" => ribbon ℂ A h r ht
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A

/-- Simple labels admitting a nonzero map to the algebra. -/
abbrev Support (A : C) := {i : SimpleClass C // Module.finrank ℂ (i.rep ⟶ A) ≠ 0}

variable (pt : ∀ g : Support A, IsTensorInvertible g.val.rep)

omit [MonObj A] in
theorem occurs (g : Support A) : ∃ f : g.val.rep ⟶ A, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero g.property)

def translate (g : Support A) : Equiv.Perm I :=
  letI := (pt g).isEquivalence_tensorLeft
  SimpleClass.equivOfEquivalence (tensorLeft g.val.rep).asEquivalence

local notation "P" => translate pt

def translateIso (g : Support A) (i : I) : (P g i).rep ≅ g.val.rep ⊗ i.rep :=
  letI := (pt g).isEquivalence_tensorLeft
  SimpleClass.mapRepIso (tensorLeft g.val.rep) i

def phase (g : Support A) (i : I) : ℂ := ((ofInvertible (pt g)).simpleScalar ℂ i : ℂ)

local notation "χ" => phase pt

omit [MonObj A] in
theorem phase_one_iff (g : Support A) (i : I) :
    χ g i = 1 ↔ Centralizes g.val.rep i.rep := by
  have e : (doubleBraiding g.val.rep i.rep).hom = χ g i • 𝟙 _ := by
    rw [← ofInvertible_spec (pt g),simpleScalar_spec ℂ,MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id]
    rfl
  constructor
  · intro eq
    rw [eq,one_smul] at e
    exact e
  · intro c
    have nz : 𝟙 (g.val.rep ⊗ i.rep) ≠ 0 := by
      let := (pt g).isEquivalence_tensorLeft
      let := simple_obj (tensorLeft g.val.rep) i.rep
      exact id_nonzero ((tensorLeft g.val.rep).obj i.rep)
    exact smul_left_injective ℂ nz (e.symm.trans (c.trans (one_smul _ _).symm))

omit [MonObj A] in
include ht in
theorem translate_twist (g : Support A) (i : I) :
    t (P g i) = χ g i * t i := by
  let e := translateIso pt g i
  have tg : t g.val = 1 := twistScalar_eq_one_of_occurs ℂ r A ht g.val g.property
  have f := r.θ.hom.naturality e.hom
  change e.hom ≫ r.θ.hom.app (g.val.rep ⊗ i.rep) = r.θ.hom.app (P g i).rep ≫ e.hom at f
  rw [r.tensor,← twistScalar_smul_id ℂ r g.val,tg,one_smul,← twistScalar_smul_id ℂ r i,
    ← twistScalar_smul_id ℂ r (P g i),← ofInvertible_spec (pt g),simpleScalar_spec ℂ] at f
  have nz : e.hom ≠ 0 := fun z => id_nonzero _ (by simpa [z] using e.hom_inv_id.symm)
  apply smul_left_injective ℂ nz
  simpa [phase,MonoidalCategory.tensorHom_def,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm] using f.symm

include h ht

theorem algebra_nonzero : (a) ≠ 0 := by
  rw [← ribbonTrace_id_eq_pivotalDimension]
  apply (h.ribbonTrace_ne_zero_iff r (𝟙 _) (by simp)).mpr
  simpa using ht

theorem translate_dimension (g : Support A) (i : I) :
    d (P g i) = d i := by
  let p := r.toBraidingTwist.toPivotal
  obtain ⟨_,nz⟩ := occurs g
  let e := (h.tensor_invertible_summand (pt g) nz).some
  have dim {X Y : C} (f : X ≅ Y) : pivotalDimension ℂ p X = pivotalDimension ℂ p Y :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p f)
  have o : pivotalDimension ℂ p g.val.rep = 1 := by
    apply mul_right_cancel₀ (algebra_nonzero h r ht)
    rw [one_mul,← pivotalDimension_tensor]
    exact dim e
  exact (dim (translateIso pt g i)).trans ((pivotalDimension_tensor ℂ p _ _).trans (by rw [o,one_mul]))

omit ht in
theorem translate_branch (g : Support A) (i : I) (j : J) : B (P g i) j = B i j := by
  let := h.1.1
  let := RightModules.rigid ℂ A h.1.2
  let := RightModules.fusion ℂ A h
  let F := (rightModuleMonad A).free
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit ℂ
  let : Simple (F.obj g.val.rep) := ((pt g).map F).simple
  obtain ⟨f,nz⟩ := occurs g
  let adj := rightModuleMonad A |>.adj
  let e := adjointHomLinearEquiv ℂ adj g.val.rep (𝟙_ (RightModules A))
  let := isIso_of_hom_simple (e.map_ne_zero_iff.mpr nz)
  let m : F.obj (P g i).rep ≅ F.obj i.rep := F.mapIso (translateIso pt g i) ≪≫
    (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerRightIso (asIso (e f)) _ ≪≫ λ_ _
  exact congrArg (Nat.cast : ℕ → ℂ)
    ((adjointHomLinearEquiv ℂ adj (P g i).rep j.rep.obj).finrank_eq.trans
      ((Linear.homCongr ℂ m (Iso.refl j.rep.obj)).finrank_eq.trans
        (adjointHomLinearEquiv ℂ adj i.rep j.rep.obj).finrank_eq.symm))

/-- Any current in the algebra has trivial monodromy with every
constituent of the underlying object of a local simple. -/
theorem phase_branch (g : Support A) (i : I) (j : J) (nz : B i j ≠ 0) :
    χ g i = 1 := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have e (l : I) : t l * B l j = B l j * twistScalar ℂ (b) j :=
    twist_restriction ℂ A h r ht l j
  have f := e (P g i)
  rw [translate_branch h pt,translate_twist r ht,← e] at f
  exact mul_right_cancel₀ (show t i ≠ 0 from (Vafa.twistUnit ℂ r i).ne_zero)
    ((mul_right_cancel₀ nz f).trans (one_mul _).symm)

theorem phase_translate (g l : Support A) (i : I) :
    χ g (P l i) = χ g i := by
  let := h.1.1
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  let v : J := fusionUnitClass ℂ
  let e : v.rep.obj.A ≅ A := (forget A).mapIso (fusionUnitClassRepIso ℂ)
  have nz : B l.val v ≠ 0 := Nat.cast_ne_zero.mpr
    (((Linear.homCongr ℂ (Iso.refl l.val.rep) e).finrank_eq).trans_ne l.property)
  have one := phase_branch h r ht pt g l.val v nz
  let f := translateIso pt l i
  have ne : f.hom ≠ 0 := fun z => id_nonzero _ (by simpa [z] using f.hom_inv_id.symm)
  have eq : χ g (P l i) = χ g l.val * χ g i :=
    congrArg (fun z : ℂˣ => (z : ℂ))
      ((ofInvertible (pt g)).simpleScalar_tensor ℂ l.val i (P l i) ne)
  rw [eq,one,one_mul]

omit h ht [MonObj A] in
theorem central_of_phase (i : I) (e : ∀ g : Support A, χ g i = 1) : Centralizes i.rep A := by
  obtain ⟨n,v,⟨m⟩⟩ := exists_rep_decomposition ℂ A
  refine (Centralizes.biproduct_right (fun j => (v j).rep) ?_).of_mono_right m.hom
  intro j
  let f := biproduct.ι (fun j => (v j).rep) j ≫ m.inv
  have nz : f ≠ 0 := by
    intro z
    apply id_nonzero (v j).rep
    simpa [f] using (show f ≫ m.hom ≫ biproduct.π (fun j => (v j).rep) j = 0 by rw [z,zero_comp])
  let g : Support A := ⟨v j,(Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nz⟩).ne'⟩
  exact ((phase_one_iff pt g i).mp (e g)).symm

end CatLib.LocalModules.Pointed
