/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:15:09 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Basic
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.RepresentationTheory.Intertwining

/-! # Projective representations from a section of an extension

A representation on which the kernel acts by scalars descends to a
projective representation. All linear intertwiners descend and lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open CategoryTheory

universe u
variable {k : Type u} [Field k] {E H : Type*} [Group E] [Group H]
    {S : GroupExtension kˣ E H}

/-- Normalize an arbitrary section by translating its values on the right. -/
def normalizedSection (S : GroupExtension kˣ E H) : S.Section where
  toFun g := S.surjInvRightHom g * (S.surjInvRightHom 1)⁻¹
  rightInverse_rightHom g := by simp

@[simp] theorem normalizedSection_one (S : GroupExtension kˣ E H) :
    normalizedSection S 1 = 1 := mul_inv_cancel _

variable (σ : S.Section)

/-- The factor set is defined by `σ g * σ h = S.inl (α g h) * σ (g * h)`. -/
def sectionFactor (g h : H) : kˣ :=
  (σ.mul_mul_mul_inv_mem_range_inl g h).choose

theorem section_product (g h : H) :
    σ g * σ h = S.inl (sectionFactor σ g h) * σ (g * h) := by
  have e : S.inl (sectionFactor σ g h) = σ g * σ h * (σ (g * h))⁻¹ :=
    (σ.mul_mul_mul_inv_mem_range_inl g h).choose_spec
  rw [e, inv_mul_cancel_right]

/-- A section sending the identity to the identity has a normalized multiplier. -/
theorem sectionFactor_unit (one : σ 1 = 1) (g : H) :
    sectionFactor σ 1 g = 1 ∧ sectionFactor σ g 1 = 1 := by
  constructor
  · apply S.inl_injective
    simpa [one] using (section_product σ 1 g).symm
  · apply S.inl_injective
    simpa [one] using (section_product σ g 1).symm

/-- Centrality and associativity imply the scalar two-cocycle equation. -/
theorem sectionFactor_cocycle (central : S.inl.range ≤ Subgroup.center E) (g h l : H) :
    sectionFactor σ g h * sectionFactor σ (g * h) l =
      sectionFactor σ h l * sectionFactor σ g (h * l) := by
  have comm := Subgroup.mem_center_iff.mp
    (central (show S.inl (sectionFactor σ h l) ∈ S.inl.range from ⟨_, rfl⟩)) (σ g)
  apply S.inl_injective
  apply mul_right_cancel (b := σ (g * h * l))
  rw [S.inl.map_mul, S.inl.map_mul, mul_assoc, ← section_product, ← mul_assoc, ← section_product,
    mul_assoc g, mul_assoc (S.inl _), ← section_product, ← mul_assoc (S.inl _) (σ g), ← comm,
    mul_assoc (σ g) (S.inl _), ← section_product, mul_assoc]

/-- A change of lifts by `b` changes the factor set by its coboundary. -/
theorem sectionFactor_change (central : S.inl.range ≤ Subgroup.center E) (τ : S.Section) :
    ∃ b : H → kˣ, (∀ g, σ g = S.inl (b g) * τ g) ∧
      ∀ g h, sectionFactor σ g h * b (g * h) = b g * b h * sectionFactor τ g h := by
  choose b hb using σ.exists_eq_inl_mul τ
  refine ⟨b, hb, fun g h => S.inl_injective ?_⟩
  have comm := Subgroup.mem_center_iff.mp
    (central (show S.inl (b h) ∈ S.inl.range from ⟨_, rfl⟩)) (τ g)
  apply mul_right_cancel (b := τ (g * h))
  rw [S.inl.map_mul, mul_assoc, ← hb, ← section_product, hb g, hb h, mul_assoc,
    ← mul_assoc (τ g), comm, mul_assoc, section_product τ, S.inl.map_mul, S.inl.map_mul,
    mul_assoc, mul_assoc]

variable (one : σ 1 = 1)
    {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k E V) (wt : ∀ r : kˣ, ∀ v : V, ρ (S.inl r) v = (r : k) • v)

/-- Restrict the action to the chosen lifts of elements of `H`. -/
def ofSection : ProjectiveRep (sectionFactor σ) where
  V := ModuleCat.of k V
  ρ g := ρ (σ g)
  ρ_one := by rw [one, map_one]
  ρ_mul g h := by
    apply LinearMap.ext
    intro v
    change (ρ (σ g) * ρ (σ h)) v = (sectionFactor σ g h : k) • ρ (σ (g*h)) v
    rw [← map_mul, section_product, map_mul, Module.End.mul_apply, wt]

variable (π : Representation k E W) (wt' : ∀ r : kˣ, ∀ w : W, π (S.inl r) w = (r : k) • w)

/-- Intertwining the section operators suffices since every group element
is a scalar times a lift. -/
def sectionHomEquiv : Representation.IntertwiningMap ρ π ≃ₗ[k]
    (ofSection σ one ρ wt ⟶ ofSection σ one π wt') where
  toFun f := ⟨ModuleCat.ofHom f.toLinearMap, fun g v =>
    Representation.IntertwiningMap.isIntertwining ρ π f (σ g) v⟩
  invFun f := f.hom.hom.intertwiningMap_of_isIntertwiningMap ρ π (by
    intro a v
    have ha : a * (σ (S.rightHom a))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        σ.rightHom_section, mul_inv_cancel]
    obtain ⟨r, hr⟩ := ha
    have e : a = S.inl r * σ (S.rightHom a) := by rw [hr, inv_mul_cancel_right]
    have h : f.hom.hom (ρ (σ (S.rightHom a)) v) =
        π (σ (S.rightHom a)) (f.hom.hom v) := f.comm _ _
    rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, wt,
      wt']
    exact (map_smul (show V →ₗ[k] W from f.hom.hom) (r : k) (ρ (σ (S.rightHom a)) v)).trans
      (congrArg ((r : k) • ·) h))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CatLib.ProjectiveRep
