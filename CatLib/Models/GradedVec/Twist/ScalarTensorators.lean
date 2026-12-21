/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:32:37 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ScalarAutoequivalence
public import CatLib.Models.GradedVec.LineVectors

/-! # Determining tensorators by their action on homogeneous lines -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜]
variable {G : Type} [Group G]
local notation "h₀" => trivialTwist 𝕜 G
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
open Functor.LaxMonoidal ScalarCocycle
variable (p q : MulAut G) (j l : scalarCocycles G 𝕜ˣ)

section
variable [(changeTwist (trivialTwist 𝕜 G) (trivialTwist 𝕜 G)).functor.Monoidal]

theorem lineScalars_tensor (hj : ∀ a b, (tensoratorAut (h₀) (h₀) (line 𝕜 a) (line 𝕜 b)).hom =
    (j.val a b : 𝕜) • 𝟙 _) (X Y : GradedVec 𝕜 G)
    {a b : G} (v : X.obj.obj ⟨a⟩) (w : Y.obj.obj ⟨b⟩) :
    (tensoratorAut (h₀) (h₀) X Y).hom.hom.app ⟨a*b⟩ (pureTensor X.obj Y.obj rfl v w) =
      (j.val a b : 𝕜) • pureTensor X.obj Y.obj rfl v w := by
  let m : line 𝕜 a ⊗ line 𝕜 b ⟶ X ⊗ Y := fromLine v ⊗ₘ fromLine w
  let z := pureTensor (line 𝕜 a).obj (line 𝕜 b).obj rfl (lineVector a) (lineVector b)
  have e : m.hom.app ⟨a*b⟩ z = pureTensor X.obj Y.obj rfl v w := by
    refine (tensorHom_pureTensor _ _ rfl (fromLine v).hom (fromLine w).hom
      (lineVector a) (lineVector b)).trans ?_
    rw [fromLine_vector,fromLine_vector]
  have n := tensoratorAut_natural (h₀) (h₀) (fromLine v) (fromLine w)
  rw [hj a b, Linear.smul_comp,Category.id_comp] at n
  rw [← e]
  exact congrArg (fun f : line 𝕜 a ⊗ line 𝕜 b ⟶ X ⊗ Y => f.hom.app ⟨a*b⟩ z) n

/-- Every monoidal structure on the underlying identity is a scalar twist. -/
theorem changeTwist_scalar :
    ∃ j : scalarCocycles G 𝕜ˣ, MonoidallyIsomorphic (changeTwist (h₀) (h₀)).functor
      (scalarAuto 1 j) := by
  choose t ht using exists_lineTensoratorScalar (h₀) (h₀)
  let j : scalarCocycles G 𝕜ˣ := ⟨t,mem_iff.mpr (isAssociatorGauge_of_lineScalars (h₀) (h₀) ht)⟩
  let i : (changeTwist (h₀) (h₀)).functor ≅ scalarAuto 1 j :=
    NatIso.ofComponents (fun X => ObjectProperty.isoMk (IsFinite 𝕜 G)
      (Discrete.natIso fun ⟨a⟩ => Iso.refl (X.obj.obj ⟨a⟩))) (by
        intro X Y f
        apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
        apply NatTrans.ext
        funext ⟨a⟩
        exact (Category.comp_id (f.hom.app ⟨a⟩)).trans (Category.id_comp _).symm)
  refine ⟨j,i,isMonoidal_of_tensor i.hom (fun X Y => ?_)⟩
  apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
  apply homogeneousTensor_ext
  intro a b v w
  change (tensoratorAut (h₀) (h₀) X Y).hom.hom.app ⟨a*b⟩ (pureTensor X.obj Y.obj rfl v w) =
    (μ (scalarAuto 1 j) X Y).hom.app ⟨a*b⟩ ((i.hom.app X ⊗ₘ i.hom.app Y).hom.app ⟨a*b⟩
      (pureTensor _ _ rfl v w))
  erw [lineScalars_tensor j ht X Y v w,tensor_pure (i.hom.app X) (i.hom.app Y) v w,
    scalarAuto_tensor 1 j X Y (rfl : a*b=a*b) v w]

end

theorem scalar_of_linePreserving (F : V ⥤ V) [F.Monoidal] [F.Additive] [F.Linear 𝕜]
    (preserves : ∀ a : G, Nonempty (F.obj (line 𝕜 a) ≅ line 𝕜 a)) :
    ∃ j : scalarCocycles G 𝕜ˣ, MonoidallyIsomorphic F (scalarAuto 1 j) := by
  obtain ⟨e⟩ := iso_changeTwist_of_preserves_lines (h₀) (h₀) F preserves
  let := Functor.Monoidal.transport e
  obtain ⟨j,h⟩ := changeTwist_scalar (𝕜 := 𝕜) (G := G)
  exact ⟨j,MonoidallyIsomorphic.trans ⟨e,Functor.Monoidal.natTransIsMonoidal_of_transport e⟩ h⟩

/-- Normal form for an arbitrary linear tensor autoequivalence. -/
theorem exists_scalarAuto (F : V ⥤ V) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear 𝕜] :
    ∃ (p : MulAut G) (j : scalarCocycles G 𝕜ˣ), MonoidallyIsomorphic F (scalarAuto p j) := by
  let : F.asEquivalence.functor.Monoidal := (inferInstance : F.Monoidal)
  let q : MulAut G := gradingGroupOfEquivalence _ (h₀) (h₀) F.asEquivalence
  have pr (a : G) : Nonempty ((F ⋙ scalarAuto q 1).obj (line 𝕜 a) ≅ line 𝕜 a) := by
    obtain ⟨e⟩ := maps_line_to_gradingGroupOfEquivalence (h₀) (h₀) F.asEquivalence a
    exact ⟨(scalarAuto q 1).mapIso e ≪≫ regradeLine q (h₀) a⟩
  obtain ⟨j,h⟩ := scalar_of_linePreserving _ pr
  let l := pull q⁻¹ j
  have eq : pull q l = j := by
    apply Subtype.ext
    funext a b
    change j.val ((q⁻¹) (q a)) ((q⁻¹) (q b)) = j.val a b
    simp
  have c := scalarAuto_comp q⁻¹ q l 1
  rw [inv_mul_cancel,one_mul,eq] at c
  exact ⟨q⁻¹,l,MonoidallyIsomorphic.cancel (scalarAuto q 1) (h.trans c.symm)⟩

end CatLib.TwistedGradedVec
