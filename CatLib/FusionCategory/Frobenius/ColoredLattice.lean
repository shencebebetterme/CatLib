/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleDescent
public import CatLib.FusionCategory.Frobenius.BraidedFieldWords
public import CatLib.FusionCategory.Frobenius.BraidedSpectrum
public import CatLib.FusionCategory.Frobenius.BraidRetract
public import CatLib.FusionCategory.Frobenius.BraidDeterminant

/-! # A full braid lattice in every field of definition

A color stabilizer contains the pure subgroup, of finite index.
Semisimplicity therefore descends first to the colored complex block
and then to *any* number-field form. The trace pairing on the image
algebra constructs a stable projective lattice over the original field.
-/

public section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory Limits ArtinBraid NumberField
open Disk.Slots
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {I : Type*} {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A]
    (S : C)

/-- The summand for an arbitrary colored word is semisimple. -/
theorem colored_semisimple (ss : PureSplitting C) :
    Representation.IsSemisimpleRepresentation (multiplicityAction w ℂ A S) := by
  let H := (endpointPerm n).ker
  let i : H →* stabilizer w := Subgroup.inclusion (pure_le_stabilizer w)
  apply Boundary.finite_semisimple ((endpointPerm n).comp (stabilizer w).subtype) i
  · intro b hb
    exact ⟨⟨b.val,hb⟩,Subtype.ext rfl⟩
  · exact by_embedding _ ((multiplicities (⨁ A) S n).comp H.subtype)
      (inclusion w ℂ A S) (inclusion_injective w ℂ A S)
      (fun g => intertwine w ℂ A S (i g))
      (all_outputs (⨁ A) _ (fun Y _ => ss _ Y n) S)

variable {w A S} {K : IntermediateField ℚ ℂ} (M : FieldForm K w A S)

include M in
theorem FieldForm.semisimple (ss : PureSplitting C) :
    M.ρ.IsSemisimpleRepresentation :=
  semisimple_of_complex_form M.ρ (multiplicityAction w ℂ A S) M.e M.he
    (colored_semisimple w A S ss)

variable [NumberField K]

/-- The lattice is finite, projective, stable under all color-preserving
braids and spans the entire original K-space. -/
def FullLattice {G V : Type*} [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : Prop :=
  letI : Module (𝓞 K) V := Module.compHom V (algebraMap (𝓞 K) K)
  ∃ L : Submodule (𝓞 K) V, L.FG ∧ Module.Projective (𝓞 K) L ∧
    Submodule.span K (L : Set V) = ⊤ ∧ ∀ g x, x ∈ L → ρ g x ∈ L

/-- No simplicity hypothesis on the source is needed. -/

theorem FieldForm.hasLattice (ss : PureSplitting C)
    (h : MonochromaticBraidSpectrum ℂ C) : FullLattice M.ρ := by
  have := M.semisimple ss
  let : Module (𝓞 K) M.V := Module.compHom M.V (algebraMap (𝓞 K) K)
  let : IsScalarTower (𝓞 K) K M.V := IsScalarTower.of_compHom (𝓞 K) K M.V
  have spec (g : stabilizer w) (z : ℂ)
      (hz : (multiplicityAction w ℂ A S g).HasEigenvalue z) : IsIntegral ℤ z := by
    obtain ⟨u,hu,hn⟩ := (eigenvalue_ambient w ℂ A S g hz).exists_hasEigenvector
    exact DiskMap.integral_of_eigenmap (X := ⨁ A) (b := g.val) h u hn
      (Module.End.mem_eigenspace_iff.mp hu)
  obtain ⟨L,hL,hspan,hstable⟩ := exists_invariant_lattice M.ρ fun g =>
    trace_isIntegral_of_subaction (M.ρ g) (multiplicityAction w ℂ A S g)
      M.e.toLinearMap M.e.injective (M.he g) (spec g)
  exact ⟨L,hL,lattice_projective hL,hspan,hstable⟩

/-- All tensor words in one fixed split form carry full lattices. -/
def SplitBraidedForm.IntegralBraids (B : SplitBraidedForm K C) : Prop :=
  ∀ {J : Type*} [Finite J] {m : ℕ} (u : Fin m → J) (F : J → B.B)
    [HasBiproduct F] (T : B.B), FullLattice (multiplicityAction u K F T)

theorem SplitBraidedForm.integralBraids (B : SplitBraidedForm K C)
    (ss : PureSplitting C) (h : MonochromaticBraidSpectrum ℂ C) : B.IntegralBraids := by
  intro J fin m u F sum T
  let := Fintype.ofFinite J
  let := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨e,he⟩ := B.equivariant_baseChange u (B.J.obj ∘ F) (B.J.obj T) F T
    (fun _ => Iso.refl _) (Iso.refl _)
  let N : FieldForm K u (B.J.obj ∘ F) (B.J.obj T) :=
    { V := T ⟶ word F u, ρ := multiplicityAction u K F T, e := e, he := he }
  exact N.hasLattice ss h

end CatLib.Frobenius.ColoredBraid
