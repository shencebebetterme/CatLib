/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:05:20 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Presentation
public import CatLib.FusionCategory.ImageDecomposition

/-! # Decomposition by a slightly degenerate subcategory

Let `X → Z` embed a slightly degenerate fusion category in another
such category and identify their symmetric centers. Then `Y = X′`
inside `Z` is slightly degenerate and `X, Y` give a relative decomposition
of `Z`. The two tensor embeddings determine the braided exterior product
`(U,V) ↦ F(U) ⊗ G(V)`. See Davydov–Nikshych–Ostrik, Proposition 4.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y Z : Model k}

/-- The transparent fusion subcategory of `Z` is the specified image of `sVec`. -/
theorem Model.transparent_eq (Z : Model k) :
    (⊤ : ClosedSimpleClasses k Z.C).centralizer = FusionImage.classes k Z.base.F Z.base.ff := by
  apply SetLike.ext
  intro i
  change braidedCentralizer (⊤ : ClosedSimpleClasses k Z.C).property i.rep ↔ Z.base.F.essImage i.rep
  rw [Z.base.transparent]
  exact ⟨fun h V => h _ (fun _ _ => trivial), fun h V _ => h V⟩

namespace Product
variable (p : Product X Y Z)

/-- The exterior product for the relative decomposition, linear and right exact
in each argument. -/
abbrev exterior : RightExactBilinearFunctor k X.C Y.C Z.C :=
  FusionImage.pairBilinear k p.left.F p.right.F

/-- The two crossings on the factors combine into the ambient crossing. -/
@[instance_reducible] def exteriorBraided : p.exterior.obj.Braided :=
  FusionImage.pairBraided p.left.F p.right.F p.centralizes

variable [Fintype (SimpleClass Z.C)]

/-- The two embedded factors have precisely the specified `sVec` in common. -/
theorem intersection_eq_center : p.L ⊓ p.R = (⊤ : ClosedSimpleClasses k Z.C).centralizer := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
  let := Fintype.ofFinite (SimpleClass (SVec k))
  by_contra ne
  have lt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne p.intersection_le_center ne)
  rw [p.intersection, Z.transparent_eq, FusionImage.fpDim, FusionImage.fpDim] at lt
  exact (lt_irrefl _ lt)

/-- The right factor has the left factor as its full centralizer as well. -/
theorem reverse_centralizer : p.R.centralizer = p.L := by
  rw [← p.centralizer_eq, ClosedSimpleClasses.doubleCentralizer, ← p.intersection_eq_center,
    sup_inf_self]

end Product

/-- An embedding of slightly degenerate categories carrying `sVec` onto `sVec`. -/
structure Subcategory (X Z : Model k) where
  j : LinearBraidedEmbedding k X.C Z.C
  compatible : ∀ W, (X.base.F ⋙ j.F).essImage W ↔ Z.base.F.essImage W

namespace Subcategory
variable (a : Subcategory X Z)

/-- The full fusion image of the subcategory in `Z`. -/
abbrev image := FusionImage.classes k a.j.F a.j.ff

theorem center_le : (⊤ : ClosedSimpleClasses k Z.C).centralizer ≤ a.image := by
  rw [Z.transparent_eq, ← ClosedSimpleClasses.property_le_iff]
  intro W h
  obtain ⟨V,⟨e⟩⟩ := (a.compatible W).mpr ((FusionImage.property k Z.base.F Z.base.ff W).mp h)
  exact (FusionImage.property k a.j.F a.j.ff W).mpr ⟨X.base.F.obj V,⟨e⟩⟩

theorem mem (W : Z.C) : a.image.centralizer.property W ↔ ∀ V, Centralizes (a.j.F.obj V) W := by
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · exact fun h V => (h _ ((FusionImage.property k a.j.F a.j.ff _).mpr
      (a.j.F.obj_mem_essImage _))).symm
  · intro h U hu
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k a.j.F a.j.ff U).mp hu
    exact (h V).symm.of_mono_right e.inv

theorem base_mem (V : SVec k) : a.image.centralizer.property (Z.base.F.obj V) :=
  (a.mem _).mpr fun W => ((Z.base.transparent _).mp (Z.base.F.obj_mem_essImage V) (a.j.F.obj W)).symm

variable [Fintype (SimpleClass Z.C)]

/-- The double centralizer reduces to the original subcategory because it contains `Z′`. -/
theorem double : a.image.centralizer.centralizer = a.image :=
  a.image.doubleCentralizer.trans (sup_eq_left.mpr a.center_le)

/-- The complementary subcategory has exactly the original symmetric center. -/
def complementBase : SuperCenter k a.image.centralizer.Category where
  toLinearBraidedEmbedding :=
    Z.base.toLinearBraidedEmbedding.restrict a.image.centralizer.property a.base_mem
  transparent W := by
    rw [LinearBraidedEmbedding.restrict_essImage]
    let P := a.image.centralizer.property
    constructor
    · intro h V
      exact (centralizes_map_iff P.ι W V).mp ((Z.base.transparent W.obj).mp h V.obj)
    · intro h
      have mem' : a.image.centralizer.centralizer.property W.obj := by
        rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
        exact fun V hv => (centralizes_map_iff P.ι W ⟨V,hv⟩).mpr (h _)
      rw [a.double] at mem'
      obtain ⟨V,⟨e⟩⟩ := (FusionImage.property _ _ _ W.obj).mp mem'
      have tv := (X.base.transparent V).mpr fun U =>
        ((a.j.centralizes U V).mp (((a.mem W.obj).mp W.property U).of_mono_right e.hom)).symm
      obtain ⟨L,⟨t⟩⟩ := tv
      exact (a.compatible _).mp ⟨L,⟨a.j.F.mapIso t ≪≫ e⟩⟩

/-- The slightly degenerate braided fusion category on the actual centralizer objects. -/
def complement : Model k := by
  letI := a.image.centralizer.fusionCategory
  exact { C := a.image.centralizer.Category
          fusion := BraidedFusionCategory.ofExisting k _
          base := a.complementBase }

/-- The relative decomposition by the embedded subcategory and its centralizer. -/
def product : Product X a.complement Z := by
  let P := a.image.centralizer.property
  let r : LinearBraidedEmbedding k P.FullSubcategory Z.C :=
    { F := P.ι, ff := Functor.FullyFaithful.ofFullyFaithful P.ι }
  refine { left := a.j
           right := r
           centralizer := ?_
           base_transparent := fun V => (Z.base.transparent _).mp ((a.compatible _).mp
             ((X.base.F ⋙ a.j.F).obj_mem_essImage V)) }
  intro W
  rw [← a.mem]
  constructor
  · rintro ⟨U,⟨e⟩⟩
    exact P.prop_of_iso e U.property
  · intro h
    exact ⟨⟨W,h⟩,⟨Iso.refl _⟩⟩

theorem add : classOf X + classOf a.complement = classOf Z := a.product.add

end Subcategory
end CatLib.SuperWitt
