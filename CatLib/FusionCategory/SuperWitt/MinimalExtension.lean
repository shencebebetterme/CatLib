/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:28:35 +08:00
-/
module
public import CatLib.FusionCategory.ModularExtension.Minimality

public import CatLib.FusionCategory.SuperWitt.Hom

/-! # Minimal nondegenerate extensions and the super-Witt homomorphism

For a slightly degenerate `B ⊆ U` with `U` nondegenerate, minimality means
that `B` is exactly the centralizer of its copy of `sVec` in `U`. Equivalently,
`FPdim(U) = 2 FPdim(B)`. The relative center of `U`, using the positive
section of this `sVec`, has complementary factors `Uʳᵉᵛ` and `B`. This gives
`[U ⊠ sVec] = [B]` and in particular kills minimal extensions of `sVec`.

See Davydov–Nikshych–Ostrik, *On the structure of the Witt group of
braided fusion categories*, §5, and the minimal extension problem in §3.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory
variable {k : Type*} [Field k] [CharZero k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    (s : SuperCenter k C) (i : LinearBraidedEmbedding k C D)

/-- The chosen super center and the whole Müger center have the same image. -/
theorem map_mugerCenter :
    (CatLib.mugerCenter C).map i.F = (s.F ⋙ i.F).essImage := by
  funext W
  apply propext
  constructor
  · rintro ⟨V,h,⟨e⟩⟩
    obtain ⟨X,⟨t⟩⟩ := (s.transparent _).mpr (mugerCenter_iff.mp h)
    exact ⟨X,⟨i.F.mapIso t ≪≫ e⟩⟩
  · rintro ⟨V,e⟩
    exact ⟨s.F.obj V, mugerCenter_iff.mpr
      ((s.transparent _).mp (s.F.obj_mem_essImage V)), e⟩

/-- Test minimality by centralizing the specified copy of super vector spaces. -/
theorem minimal_iff : i.IsMinimal ↔
    ∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W := by
  rw [LinearBraidedEmbedding.IsMinimal, map_mugerCenter s i]
  exact ⟨fun h W => h ▸ FusionImage.centralizer_essImage (s.F ⋙ i.F) W, fun h =>
    funext fun W => propext ((FusionImage.centralizer_essImage _ W).trans (h W).symm)⟩

/-- Test the complementary centralizer condition on objects of the source. -/
theorem centralizerImage
    (h : CatLib.braidedCentralizer i.F.essImage = (CatLib.mugerCenter C).map i.F) (W : D) :
    (s.F ⋙ i.F).essImage W ↔ ∀ V, Centralizes (i.F.obj V) W := by
  rw [← map_mugerCenter, ← h]
  exact FusionImage.centralizer_essImage i.F W


end CatLib.SuperCenter

namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B : Model k} {U : Witt.Model k}

/-- The centralizer and dimension tests for minimal extensions in
arbitrary category universes, before passing to the Witt groups. -/
theorem _root_.CatLib.SuperCenter.minimal_iff_fpDim
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (s : SuperCenter k C) (i : LinearBraidedEmbedding k C D) (nd : IsMugerNondegenerate D) :
    (∀ W, i.F.essImage W ↔ ∀ V, Centralizes (i.F.obj (s.F.obj V)) W) ↔
      2 * fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let j := s.toLinearBraidedEmbedding.trans i
  constructor
  · intro h
    let := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
    let := Fintype.ofFinite (SimpleClass (SVec k))
    let := Fintype.ofFinite (SimpleClass C)
    let := Fintype.ofFinite (SimpleClass D)
    have e := (FusionImage.classes k j.F j.ff).fpDim_mul_centralizer_of_ambient_nondegenerate nd
    rwa [FusionImage.centralizer_eq k j.F j.ff i.F i.ff h,
      FusionImage.fpDim, FusionImage.fpDim, SVec.globalFPDim] at e
  · intro h
    apply FusionImage.centralizer_of_globalFPDim k j.F j.ff i.F i.ff nd
    · exact fun V W => (i.centralizes _ _).mpr
        ((s.transparent _).mp (s.F.obj_mem_essImage V) W)
    · rwa [SVec.globalFPDim]

/-- A nondegenerate extension `i : B ↪ U` is minimal when
`i(B) = i(sVec)′` in `U`. -/
abbrev IsMinimalExtension (B : Model k) (U : Witt.Model k) (i : LinearBraidedEmbedding k B.C U.C) : Prop :=
  i.IsMinimal

variable (i : LinearBraidedEmbedding k B.C U.C)

/-- Minimality of the extension is equivalent to the dimension ratio `2`. -/
theorem isMinimalExtension_iff :
    IsMinimalExtension B U i ↔
      2 * fusionGlobalFPDim (C := B.C) k = fusionGlobalFPDim (C := U.C) k :=
  (B.base.minimal_iff i).trans (B.base.minimal_iff_fpDim i U.nd)

/-- The central action on `U` given by the positive section of the embedded `sVec`. -/
abbrev extensionOver (B : Model k) (U : Witt.Model k) (i : LinearBraidedEmbedding k B.C U.C) :
    Over k U.C where
  j := (B.base.toLinearBraidedEmbedding.trans i).trans U.centerProduct.leftEmbedding
  faithfulUnderlying := B.base.ff.comp i.ff

/-- In `Z_{sVec}(U)`, the centralizer of the negative section of `U` is the
positive image of `B`. This gives the relative decomposition before passing
to Witt classes. -/
theorem extension_decomposition (h : IsMinimalExtension B U i) :
    ∃ A : Model k, Nonempty (LinearBraidedEquivalence k U.reverse.tensorSVec.C A.C) ∧
      Nonempty (Product A B (extensionOver B U i).center) := by
  let := FusionCategory.center k U.C
  let := BraidedFusionCategory.ofExisting k (Center U.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center U.C)
  let := Fintype.ofFinite (SimpleClass (Center U.C))
  have h := (B.base.minimal_iff i).mp h
  let T := extensionOver B U i
  let S := Complement.sub T.j
  let p := U.centerProduct
  let r := p.rightEmbedding
  let l := i.trans p.leftEmbedding
  have hr (V : U.reverse.C) : S.property (r.F.obj V) := (Complement.mem T.j _).mpr fun W =>
    ((p.centralizer _).mp (p.G.obj_mem_essImage V) (i.F.obj (B.base.F.obj W))).symm
  have hl (V : B.C) : S.property (l.F.obj V) := (Complement.mem T.j _).mpr fun W =>
    (p.leftEmbedding.centralizes _ _).mpr (((h _).mp (i.F.obj_mem_essImage V) W).symm)
  let a := r.restrict S.property hr
  let b := l.restrict S.property hl
  apply exists_baseChange_product (X := U.reverse) (B := B) (Z := T.center) a b
  intro W
  change b.F.essImage W ↔ ∀ V, Centralizes (a.F.obj V) W
  rw [show b.F.essImage W ↔ l.F.essImage W.obj from l.restrict_essImage S.property hl W]
  constructor
  · rintro ⟨V,⟨e⟩⟩ Y
    exact (centralizes_map_iff S.property.ι (a.F.obj Y) W).mp
      ((((p.centralizer _).mp (p.G.obj_mem_essImage Y) (i.F.obj V)).symm).of_mono_right e.inv)
  · intro w
    obtain ⟨V,⟨e⟩⟩ := (p.swap.centralizer W.obj).mpr fun Y =>
      (centralizes_map_iff S.property.ι (a.F.obj Y) W).mpr (w Y)
    have mem : i.F.essImage V := (h V).mpr fun Y =>
      (p.leftEmbedding.centralizes _ _).mp
        ((((Complement.mem T.j _).mp W.property Y).symm).of_mono_right e.hom)
    obtain ⟨Y,⟨t⟩⟩ := mem
    exact ⟨Y,⟨p.F.mapIso t ≪≫ e⟩⟩

/-- The class of a minimal extension `U` maps to the class of `B`. -/
theorem baseChange_of_minimalExtension (h : IsMinimalExtension B U i) :
    baseChange k (Witt.classOf U) = classOf B := by
  obtain ⟨A,⟨e⟩,⟨p⟩⟩ := extension_decomposition i h
  have eq := p.add.trans (center_zero (extensionOver B U i))
  rw [← of_equivalence (X := U.reverse.tensorSVec) (Y := A) e, ← baseChange_classOf,
    Witt.reverse_class, map_neg, neg_add_eq_zero] at eq
  exact eq

/-- For any embedded `sVec` in a nondegenerate category `U`, its centralizer
represents the scalar extension of the Witt class of `U`. -/
theorem baseChange_eq_complement [Fintype (SimpleClass U.C)]
    (j : LinearBraidedEmbedding k (SVec k) U.C) :
    baseChange k (Witt.classOf U) = classOf (Complement.model j U.nd) := by
  let P := (Complement.sub j).property
  let a : LinearBraidedEmbedding k (Complement.model j U.nd).C U.C :=
    { F := P.ι, ff := Functor.FullyFaithful.ofFullyFaithful P.ι }
  exact baseChange_of_minimalExtension (B := Complement.model j U.nd) (U := U) a
    ((isMinimalExtension_iff (B := Complement.model j U.nd) (U := U) a).mpr
      (Complement.fpDim j U.nd))

/-- Every minimal modular extension of `sVec` belongs to the kernel of `W → sW`. -/
theorem baseChange_eq_zero_of_minimalExtension
    (j : LinearBraidedEmbedding k (SVec k) U.C) (h : IsMinimalExtension (sVec k) U j) :
    baseChange k (Witt.classOf U) = 0 :=
  (baseChange_of_minimalExtension j h).trans sVec_zero

/-- A nondegenerate category of FP dimension four containing `sVec` maps to zero. -/
theorem baseChange_eq_zero_of_fpDim_four (j : LinearBraidedEmbedding k (SVec k) U.C)
    (h : fusionGlobalFPDim (C := U.C) k = 4) : baseChange k (Witt.classOf U) = 0 := by
  apply baseChange_eq_zero_of_minimalExtension j
  apply (isMinimalExtension_iff (B := sVec k) (U := U) j).mpr
  change 2 * fusionGlobalFPDim (C := SVec k) k = _
  rw [SVec.globalFPDim, h]
  norm_num

end CatLib.SuperWitt
