/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:29:23 +08:00
-/
module

public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.DFinsupp

/-! # The stabilizer and its twisted multiplication basis (EGNO 7.12.20)

Suppose the endomorphisms of an object are graded by a group, the degree-one
endomorphisms are scalar, and every nonzero homogeneous map is invertible.
The support is a subgroup, and choosing a normalized generator in each
nonzero degree gives a basis with multiplication twisted by a two-cocycle.

The product is written in diagrammatic order, `f ≫ g`. No restriction on
the order of the group or on the characteristic is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k G : Type*) [Field k] [Group G] {M : Type*} [Category* M] [Preadditive M]
    [Linear k M] (U : M) (d : G → Submodule k (U ⟶ U))
    (id_mem : 𝟙 U ∈ d 1)
    (mul_mem : ∀ g h (f f' : U ⟶ U), f ∈ d g → f' ∈ d h → f ≫ f' ∈ d (g * h))
    (iso : ∀ g (f : U ⟶ U), f ∈ d g → f ≠ 0 → IsIso f)
    (scalar : ∀ f ∈ d 1, ∃ a : k, f = a • 𝟙 U)
    (ind : iSupIndep d) (spans : ⨆ g, d g = ⊤) (nz : ¬ IsZero U)

include id_mem mul_mem ind spans in
/-- In a group grading the inverse of a homogeneous isomorphism has inverse
degree. Separate out that component of the inverse, then use independence
in degree one. -/
theorem inv_mem_of_homogeneous {g : G} {f : U ⟶ U} [IsIso f] (hf : f ∈ d g) :
    inv f ∈ d g⁻¹ := by
  let K := ⨆ h, ⨆ (_ : h ≠ (1 : G)), d h
  have split (z : U ⟶ U) (hz : z ∈ ⨆ h, d h) :
      ∃ y ∈ d g⁻¹, f ≫ z - f ≫ y ∈ K := by
    refine Submodule.iSup_induction d (motive := fun z => ∃ y ∈ d g⁻¹, f ≫ z - f ≫ y ∈ K)
      hz ?_ ?_ ?_
    · intro h z hz
      by_cases e : g * h = 1
      · have eq : g⁻¹ = h := inv_eq_of_mul_eq_one_right e
        exact ⟨z, eq.symm ▸ hz, by simp⟩
      · refine ⟨0, zero_mem _, ?_⟩
        rw [comp_zero, sub_zero]
        exact Submodule.mem_iSup_of_mem (g * h)
          (Submodule.mem_iSup_of_mem e (mul_mem g h f z hf hz))
    · exact ⟨0, zero_mem _, by simp⟩
    · intro x y hx hy
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [Preadditive.comp_add, Preadditive.comp_add, add_sub_add_comm]
      exact add_mem hxa hyb
  obtain ⟨y, hy, h⟩ := split (inv f) (by rw [spans]; exact Submodule.mem_top)
  have h1 : f ≫ inv f - f ≫ y ∈ d 1 := by
    rw [IsIso.hom_inv_id]
    exact sub_mem id_mem (by simpa using mul_mem g g⁻¹ f y hf hy)
  have eq : inv f = y := (cancel_epi f).mp
    (sub_eq_zero.mp (Submodule.disjoint_def.mp (ind 1) _ h1 h))
  exact eq.symm ▸ hy

include id_mem mul_mem scalar ind spans in
/-- Each nonzero homogeneous piece is the line through any invertible
homogeneous map in it. -/
theorem proportional_of_homogeneous {g : G} {f z : U ⟶ U} [IsIso f] (hf : f ∈ d g)
    (hz : z ∈ d g) : ∃ a : k, z = a • f := by
  have hi := inv_mem_of_homogeneous k G U d id_mem mul_mem ind spans hf
  obtain ⟨a, ha⟩ := scalar (z ≫ inv f) (by simpa using mul_mem _ _ _ _ hz hi)
  refine ⟨a, (cancel_mono (inv f)).mp ?_⟩
  rw [ha, Linear.smul_comp, IsIso.hom_inv_id]

include id_mem mul_mem iso scalar ind spans nz

/-- The homogeneous support is a subgroup. In a basis indexed by this subgroup,
composition is given by a normalized multiplication cochain for the trivial
associator, equivalently a normalized group two-cocycle. -/
theorem exists_stabilizer_basis :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (t : Module.Basis H k (U ⟶ U)),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧ ψ 1 1 = 1 ∧
      (∀ g : H, t g ∈ d g.val) ∧ t 1 = 𝟙 U ∧
      ∀ g h, t g ≫ t h = (ψ g h : k) • t (g * h) := by
  classical
  have nonzero (f : U ⟶ U) [IsIso f] : f ≠ 0 :=
    fun e => nz (IsZero.of_mono_eq_zero f e)
  let H : Subgroup G := {
    carrier := {g | ∃ f ∈ d g, f ≠ 0}
    one_mem' := ⟨𝟙 U, id_mem, nonzero _⟩
    mul_mem' := by
      rintro g h ⟨f, hf, nf⟩ ⟨z, hz, nz⟩
      let := iso g f hf nf
      let := iso h z hz nz
      exact ⟨f ≫ z, mul_mem g h f z hf hz, nonzero _⟩
    inv_mem' := by
      rintro g ⟨f, hf, nf⟩
      let := iso g f hf nf
      exact ⟨inv f, inv_mem_of_homogeneous k G U d id_mem mul_mem ind spans hf, nonzero _⟩ }
  have chooseMap (g : H) : ∃ f ∈ d g.val, f ≠ 0 ∧ (g = 1 → f = 𝟙 U) := by
    by_cases eq : g = 1
    · subst g
      exact ⟨𝟙 U, id_mem, nonzero _, fun _ => rfl⟩
    obtain ⟨f, hf, nf⟩ := g.property
    exact ⟨f, hf, nf, fun e => (eq e).elim⟩
  choose t ht nt et using chooseMap
  have one : t 1 = 𝟙 U := et 1 rfl
  let (g : H) : IsIso (t g) := iso _ _ (ht g) (nt g)
  have prop (g : H) {z : U ⟶ U} (hz : z ∈ d g.val) : ∃ a : k, z = a • t g :=
    proportional_of_homogeneous k G U d id_mem mul_mem scalar ind spans (ht g) hz
  have independent : LinearIndependent k t :=
    (ind.comp (Subtype.val_injective (p := fun g => g ∈ H))).linearIndependent _ ht nt
  have total : ⊤ ≤ Submodule.span k (Set.range t) := by
    rw [← spans]
    refine iSup_le fun g z hz => ?_
    by_cases zero : z = 0
    · exact zero.symm ▸ zero_mem _
    let h : H := ⟨g, z, hz, zero⟩
    obtain ⟨a, ha⟩ := prop h hz
    rw [ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨h, rfl⟩)
  have coeff (g h : H) : ∃ a : kˣ, t g ≫ t h = (a : k) • t (g * h) := by
    obtain ⟨a, ha⟩ := prop (g * h) (mul_mem _ _ _ _ (ht g) (ht h))
    have na : a ≠ 0 := fun e => nonzero (t g ≫ t h) (by rw [ha, e, zero_smul])
    exact ⟨Units.mk0 a na, ha⟩
  choose ψ hψ using coeff
  have cocycle : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ := by
    intro g h l
    rw [one_mul]
    apply Units.ext
    apply smul_left_injective k (nt (g * (h * l)))
    have e := Category.assoc (t g) (t h) (t l)
    rw [hψ, Linear.smul_comp, hψ, hψ h l, Linear.comp_smul, hψ, smul_smul, smul_smul,
      mul_assoc g h l] at e
    exact e
  have normalized : ψ 1 1 = 1 := by
    apply Units.ext
    apply smul_left_injective k (nt 1)
    simpa only [one_mul, one, Category.id_comp, Units.val_one, one_smul] using (hψ 1 1).symm
  refine ⟨H, ψ, Module.Basis.mk independent total, cocycle, normalized, ?_, ?_, ?_⟩
  · simpa only [Module.Basis.mk_apply] using ht
  · simpa only [Module.Basis.mk_apply] using one
  · simpa only [Module.Basis.mk_apply] using hψ

end CatLib.FiniteGroupRepresentations
