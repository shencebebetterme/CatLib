/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 16:53:04 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleCondensation
public import CatLib.FusionCategory.Pointed.SubgroupFullCenter
public import CatLib.TensorCategory.Module.FullCenterQuotient

/-! # Evaluation at the identity block and the full center

The algebra map U A(H,F,γ,ε) → k_γ[F] given by f ↦ f(1) is epic.
Its central lift is an isomorphism when F = H, identifying the
Davydov–Simmons model with the full center for the very same cochain.
See Davydov–Simmons, *On Lagrangian algebras in group-theoretical
braided fusion categories*, §2.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec FusionCenter
open scoped Classical MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
  centerRigid FusionCategory.center

section
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Evaluation f ↦ f(1) lands in the graded line supported on a ∈ F. -/
def blockEval (a : G) : P.transferFiber a →ₗ[k] (PLift (a ∈ P.F) → k) where
  toFun f _ := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
/-- Any coordinate can be prescribed on the identity coset. -/
theorem blockEval_surjective (a : G) : Function.Surjective (P.blockEval a) := by
  intro v
  by_cases ha : a ∈ P.F
  · let q : G ⧸ P.H := QuotientGroup.mk 1
    have act : P.active a q.out := (P.active_mul_iff a q.out (P.out_mem 1)).mp
      (by simp [q,active,rightConjugation,ha])
    let t := P.transition a q.out (q.out⁻¹*1)
    refine ⟨P.extend h a (fun _ => v ⟨ha⟩ / (t : k)),?_⟩
    funext i
    change (t : k) * (if _ : P.active a q.out then v ⟨ha⟩ / (t : k) else 0) = v i
    rw [dite_eq_left act,mul_div_cancel₀ _ t.ne_zero]
  · exact ⟨0,funext fun i => (ha i.down).elim⟩

variable [Fintype G]
local notation "T" => TwistedGradedVec ω h
local notation "𝓛" => Mon.X (P.algebra h n)
local notation "K" => SubgroupAlgebra.algebra P.F (Set.toFinite _) P.γ P.assoc h
local notation "Vₚ" => P.diagram
local notation "Vₖ" => ObjectProperty.FullSubcategory.obj (supportedLines k (P.F : Set G) (Set.toFinite _))

/-- Projection onto the identity block of the underlying graded space. -/
def blockProjection : (Center.forget T).obj (𝓛) ⟶ (K).X :=
  ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ => ModuleCat.ofHom (P.blockEval a))

instance blockProjection_epi : Epi (P.blockProjection h n) := by
  have (a : Discrete G) : Epi ((P.blockProjection h n).hom.app a) :=
    (ModuleCat.epi_iff_surjective _).mpr (P.blockEval_surjective h a.as)
  exact (IsFinite k G).ι.epi_of_epi_map (NatTrans.epi_of_epi_app (P.blockProjection h n).hom)

omit [Fintype G] in
include n in
theorem blockProduct_identity {a b : G} (ha : a ∈ P.F) (hb : b ∈ P.F) :
    P.blockProduct a b 1 = P.γ ⟨a,ha⟩ ⟨b,hb⟩ := by
  have one (t : G) : rightConjugation 1 t = t := by simp [rightConjugation]
  rw [blockProduct,one,one,P.mulCoeff_of_mem ha hb]
  simp [conjugationCochain,n.left,n.middle,n.right]

/-- Evaluation preserves e_a e_b = γ(a,b)e_{ab} and the normalized unit. -/
instance blockProjection_isMonHom : IsMonHom (P.blockProjection h n) where
  one_hom := by
    change (𝟙 _ ≫ η[𝓛].f) ≫ P.blockProjection h n = _
    rw [Category.id_comp]
    apply ObjectProperty.hom_ext (IsFinite k G)
    change P.unitMap n ≫ (P.blockProjection h n).hom = SubgroupAlgebra.unitMap P.F (Set.toFinite _) P.γ
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    intro v
    by_cases ha : a = 1
    · subst a
      obtain ⟨r,rfl⟩ := unitVector_spans v
      erw [map_smul,map_smul]
      apply congrArg (r • ·)
      funext i
      erw [NatTrans.comp_app,ModuleCat.comp_apply,P.unitMap_one,SubgroupAlgebra.unitMap_one]
      rfl
    · have sub := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G a ha)
      rw [show v = 0 from sub.elim _ _,map_zero,map_zero]
  mul_hom := by
    change (𝟙 _ ≫ μ[𝓛].f) ≫ P.blockProjection h n = _
    rw [Category.id_comp]
    apply ObjectProperty.hom_ext (IsFinite k G)
    let p : Vₚ ⟶ Vₖ := (P.blockProjection h n).hom
    change P.multiplication h ≫ p = (p ⊗ₘ p) ≫ SubgroupAlgebra.multiplication P.F (Set.toFinite _) P.γ
    apply homogeneousTensor_ext Vₚ Vₚ
    intro a b v₀ w₀
    let v : P.transferFiber a := v₀
    let w : P.transferFiber b := w₀
    change p.app _ ((P.multiplication h).app _ (pureTensor Vₚ Vₚ rfl v w)) =
      (SubgroupAlgebra.multiplication P.F (Set.toFinite _) P.γ).app _
        ((p ⊗ₘ p).app _ (pureTensor Vₚ Vₚ rfl v w))
    erw [tensorHom_pureTensor,P.multiplication_apply]
    funext i
    have hv : a ∉ P.F → v.val 1 = 0 := fun ne =>
      v.property.1 1 (by simpa [active,rightConjugation] using ne)
    have hw : b ∉ P.F → w.val 1 = 0 := fun ne =>
      w.property.1 1 (by simpa [active,rightConjugation] using ne)
    change (P.blockProduct a b 1 : k) * v.val 1 * w.val 1 = _
    by_cases ha : a ∈ P.F
    · by_cases hb : b ∈ P.F
      · erw [P.blockProduct_identity n ha hb,SubgroupAlgebra.multiplication_apply _ _ _ ha hb]
        rfl
      · erw [SubgroupAlgebra.off_zero P.F (Set.toFinite _) hb (p.app _ w),pureTensor_zero_right,
          map_zero,hw hb,mul_zero]
        rfl
    · erw [SubgroupAlgebra.off_zero P.F (Set.toFinite _) ha (p.app _ v),pureTensor_zero_left,
        map_zero,hv ha,mul_zero,zero_mul]
      rfl

variable [IsAlgClosed k]

/-- Evaluation at the identity block induces the canonical algebra map
A(H,F,γ,ε) → Z(k_γ[F]) by the universal property of the full center. -/
def toSubgroupCenter : P.algebra h n ⟶ subgroupFullCenter h P.F P.γ P.assoc := by
  let Z := FullCenter.ofFusion k (K).X
  let v := P.blockProjection h n
  let : Epi v := P.blockProjection_epi h n
  let : Epi ((𝓛).1 ◁ v) := inferInstanceAs (Epi ((tensorLeft (𝓛).1).map v))
  have cent := FullCenter.central_of_epi (L := 𝓛) v
  exact { hom := Z.lift v cent, isMonHom_hom := Z.lift_isMonHom v cent }

end

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → 𝕜ˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    {H K : Subgroup G} {φ : H → H → 𝕜ˣ} {ψ : K → K → 𝕜ˣ}
    (hφ : IsSubgroupAlgebraCochain ω H φ) (hψ : IsSubgroupAlgebraCochain ω K ψ)

/-- A(H,H,γ,ε_γ) ≅ Z(k_γ[H]) as algebras in Z(Vec_G^ω).
The comparison induced by evaluation is a map between Lagrangian algebras. -/
def fullSupportIsoFullCenter :
    hφ.fullSupport.algebra h n ≅ subgroupFullCenter h H φ hφ := by
  let f := (hφ.fullSupport.toSubgroupCenter h n).hom
  let : IsMonHom f := (hφ.fullSupport.toSubgroupCenter h n).isMonHom_hom
  let : IsIso f := ((hφ.fullSupport.lagrangian_iff h n).mpr rfl).isIso
    (subgroupFullCenter_lagrangian h H φ hφ) f
  exact Mon.mkIso' (M := (hφ.fullSupport.algebra h n).X)
    (N := (subgroupFullCenter h H φ hφ).X) (asIso f)

/-- Morita-equivalent twisted subgroup algebras determine isomorphic
full-support section algebras, by Morita invariance of their full centers. -/
theorem fullSupport_iso_of_morita (mor : AlgebraMoritaEquivalent
    (SubgroupAlgebra.algebra H (Set.toFinite _) φ hφ h)
    (SubgroupAlgebra.algebra K (Set.toFinite _) ψ hψ h)) :
    Nonempty (hφ.fullSupport.algebra h n ≅ hψ.fullSupport.algebra h n) := by
  let B := SubgroupAlgebra.algebra H (Set.toFinite _) φ hφ h
  let D := SubgroupAlgebra.algebra K (Set.toFinite _) ψ hψ h
  obtain ⟨i⟩ := FullCenter.algebraIso_of_morita (FullCenter.ofFusion 𝕜 B.X)
    (FullCenter.ofFusion 𝕜 D.X) mor
  exact ⟨fullSupportIsoFullCenter h n hφ ≪≫ (CommMon.forget₂Mon _).mapIso i ≪≫
    (fullSupportIsoFullCenter h n hψ).symm⟩

end CatLib.TwistedEtaleDatum
