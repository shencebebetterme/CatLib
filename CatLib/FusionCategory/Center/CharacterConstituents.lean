module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.PrimitiveCharacter
public import CatLib.FusionCategory.Dimension.CharacterDNumber

/-! # Distinct character constituents of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Any family of distinct one-dimensional characters embeds in the simple
constituents of the induced unit. This counts repeated formal codegrees
with their full multiplicity, including nonreal conjugate characters. -/
theorem character_constituents {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ i, dualCodegree (χ i) ≠ 0) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C:=C)), ∀ i,
      pivotalDimension ℂ p (b i).1.rep.1 =
        (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2)/dualCodegree (χ i) := by
  let := FusionCategory.ofExisting ℂ C
  let ξ (i : ι) := (starRingEnd ℂ).comp (χ i)
  choose A sa lines dim using fun i =>
    primitive_character_eigenline p hs (χ i) (ξ i) (character_dual_eq_conjugate (χ i)) (nz i)
  let (i : ι) : Simple (A i) := sa i
  choose s ns eig line using lines
  let B (i : ι) := SimpleClass.of (A i)
  let e (i : ι) : (B i).rep ≅ A i := SimpleClass.repOfIso (A i)
  have occurs (i) : B i ∈ inducedUnitSupport := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨(e i).hom ≫ s i,by simpa using ns i⟩).ne'⟩
  have inj : Function.Injective B := by
    intro i j eq
    by_contra ne
    obtain ⟨l,diff⟩ := sep i j ne
    obtain ⟨v⟩ : Nonempty (A i ≅ A j) := SimpleClass.of_eq_iff.mp eq
    let f := v.hom ≫ s j
    have nf : f≠0 := by simpa [f] using ns j
    obtain ⟨c,hc⟩ := line i f
    have left : f ≫ transferEnd ℂ p l.rep = ξ i (GrothendieckRing.of l.rep) • f := by
      rw [hc,Linear.smul_comp,eig,smul_comm]
    have right : f ≫ transferEnd ℂ p l.rep = ξ j (GrothendieckRing.of l.rep) • f := by
      dsimp only [f]; rw [Category.assoc,eig,Linear.comp_smul]
    exact diff ((starRingEnd ℂ).injective (smul_left_injective ℂ nf (left.symm.trans right)))
  refine ⟨⟨fun i => ⟨B i,occurs i⟩,fun i j h => inj (congrArg Subtype.val h)⟩,fun i => ?_⟩
  exact (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
    (pivotalDimension_iso p ((Center.forget C).mapIso (e i)))).trans (dim i)

/-- At a chosen embedding the same character list gives central simple
dimensions equal to the image of the global dimension divided by the
listed formal codegrees. -/
theorem character_constituents_at {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ i, dualCodegree (χ i) ≠ 0) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C:=C)), ∀ i,
      σ (pivotalDimension ℂ p (b i).1.rep.1) =
        σ (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2)/dualCodegree (χ i) := by
  let ξ (i : ι) := σ.symm.toRingEquiv.toRingHom.comp (χ i)
  have code (i) : dualCodegree (ξ i) = σ.symm (dualCodegree (χ i)) := by
    simp [ξ,dualCodegree]
  obtain ⟨b,hb⟩ := character_constituents p hs ξ (fun i j ne => by
    obtain ⟨l,diff⟩ := sep i j ne
    exact ⟨l,fun e => diff (σ.symm.injective e)⟩) (fun i => by simpa only [code,map_ne_zero] using nz i)
  refine ⟨b,fun i => ?_⟩
  rw [hb,code,map_div₀,σ.apply_symm_apply]

end CatLib.InducedUnit
