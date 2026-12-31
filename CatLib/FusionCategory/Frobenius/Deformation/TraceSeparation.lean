/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:41:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.FiniteOrbit
public import CatLib.FusionCategory.Frobenius.Deformation.FiniteExtensions
public import CatLib.RepresentationTheory.UnipotentInvariants

/-! # Finiteness from traces on a simple constituent

Burnside's theorem and a finite spanning set replace any character
orthogonality argument requiring division by the order of a group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

variable [FiniteDimensional K V]

theorem trace_right_zero {T : End K V} (h : ∀ M, LinearMap.trace K V (T * M) = 0) :
    T = 0 := by
  ext x
  change T x = 0
  by_contra n
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one K n
  have a : T * φ.smulRight x = φ.smulRight (T x) := by
    ext y
    simp
  have w := h (φ.smulRight x)
  rw [a,LinearMap.trace_smulRight,e] at w
  exact one_ne_zero w

variable [IsAlgClosed K]

theorem spans (s : ρ.IsIrreducible) : Submodule.span K (range ρ) = ⊤ := by
  apply top_unique
  intro X hx
  clear hx
  obtain ⟨a,rfl⟩ := RepresentationTheory.asAlgebraHom_surjective_of_irreducible ρ X
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b x y => rw [map_add]; exact Submodule.add_mem _ x y
  | single g c =>
    rw [Representation.asAlgebraHom_single]
    exact Submodule.smul_mem _ c (Submodule.subset_span (mem_range_self _))

/-- Only finitely many left translates of the character on the specified
subgroup are needed to recover all its matrices. -/
theorem finite_of_translates (s : ρ.IsIrreducible)
    (a : ∀ g, (range (fun h => LinearMap.trace K V (ρ (j h * g)))).Finite) :
    (range (ρ.comp j)).Finite := by
  have fg := (Submodule.fg_iff_finiteDimensional (Submodule.span K (range ρ))).mpr inferInstance
  obtain ⟨F,d,w⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  let r (M : End K V) (i : F) := LinearMap.trace K V (M * i.val)
  have inj : Injective r := by
    intro M N e
    apply sub_eq_zero.mp
    apply trace_right_zero
    let q := (LinearMap.trace K V).comp (LinearMap.mulLeft K (M-N))
    have m : Submodule.span K (F : Set (End K V)) ≤ LinearMap.ker q := by
      apply Submodule.span_le.mpr
      intro Y h
      change LinearMap.trace K V ((M-N) * Y) = 0
      rw [sub_mul,map_sub,sub_eq_zero]
      exact congrFun e ⟨Y,h⟩
    rw [← w,spans s] at m
    exact fun Y => m Submodule.mem_top
  have z (i : F) : (range (fun h => r (ρ (j h)) i)).Finite := by
    obtain ⟨g,e⟩ := d i.property
    simp only [r,← e,← map_mul]
    exact a g
  apply Set.Finite.of_finite_image (f := r) _ inj.injOn
  apply (Set.Finite.pi' z).subset
  rintro _ ⟨_,⟨h,rfl⟩,rfl⟩ i
  exact ⟨h,rfl⟩

theorem finite_of_traces (s : ρ.IsIrreducible)
    (t : (range (fun g => LinearMap.trace K V (ρ g))).Finite) : (range ρ).Finite :=
  finite_of_translates (j := MonoidHom.id G) s
    fun g => t.subset (range_subset_iff.mpr fun h => ⟨h*g,rfl⟩)

end CatLib.Frobenius.Deformation
