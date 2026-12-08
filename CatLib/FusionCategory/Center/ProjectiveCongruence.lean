module

public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.Modular.ProjectiveKronecker

/-! # Projective congruence for complex modular categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix CongruenceProjection
open scoped Classical MatrixGroups ComplexConjugate Kronecker
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
    [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
    [fl : Fintype (SimpleClass A)] (r : RibbonStructure A) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass A
local notation "M" => SimpleClass (Center A)
local notation "GL₁" => GL L ℂ
local notation "N" => ribbonTwistLevel r

/-- The unnormalized positive Hopf-link matrix of a modular category as an invertible matrix. -/
def ribbonHopfGL : GL₁ := GeneralLinearGroup.mkOfDetNeZero (r.sMatrix ℂ) (by
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  cases Subsingleton.elim fl (Fintype.ofFinite L)
  exact hm)

/-- Inverse ribbon twists on simple labels, using the positive Hopf-link convention. -/
def ribbonTranslationGL : GL₁ :=
  ⟨diagonal (fun i => (twistScalar ℂ r i)⁻¹),diagonal (twistScalar ℂ r),
    by rw [diagonal_mul_diagonal,← diagonal_one]; congr 1; funext i
       exact inv_mul_cancel₀ (Vafa.twistUnit ℂ r i).ne_zero,
    by rw [diagonal_mul_diagonal,← diagonal_one]; congr 1; funext i
       exact mul_inv_cancel₀ (Vafa.twistUnit ℂ r i).ne_zero⟩

include hm in
/-- Nonsingularity distinguishes the normalized Hopf-link characters. -/
theorem hopfLinkCharacter_injective_of_isModular : Function.Injective (hopfLinkCharacter r) := by
  let s := ribbonHopfGL r hm
  intro i j eq
  by_contra ne
  have proportional (k : L) : ribbonSimpleDimension r j * s.val i k =
      ribbonSimpleDimension r i * s.val j k := by
    have ev := DFunLike.congr_fun eq (GrothendieckRing.of k.rep)
    rw [hopfLinkCharacter_simple,hopfLinkCharacter_simple,div_eq_div_iff
      (ribbonDimension_ne_zero r i) (ribbonDimension_ne_zero r j)] at ev
    exact (mul_comm _ _).trans (ev.trans (mul_comm _ _))
  have e : ribbonSimpleDimension r j * ((s.val*s.inv) i i) =
      ribbonSimpleDimension r i * ((s.val*s.inv) j i) := by
    simp only [Matrix.mul_apply,Finset.mul_sum,←mul_assoc,proportional]
  rw [s.val_inv,Matrix.one_apply_eq,Matrix.one_apply_ne (Ne.symm ne),mul_one,mul_zero] at e
  exact ribbonDimension_ne_zero r j e

/-- Simple-basis coordinates of a unitary action, with indices relabeled by an equivalence. -/
private def matrixAction {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Group G]
    (e : I ≃ J) (R : G →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)) :
    G →* GL I ℂ := by
  let lin : G →* LinearMap.GeneralLinearGroup ℂ (EuclideanSpace ℂ J) :=
    { toFun := fun g => LinearMap.GeneralLinearGroup.ofLinearEquiv (R g).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  exact (Units.map ((reindexRingEquiv ℂ e.symm).toMonoidHom)).comp <|
    (Units.map (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun J ℂ).toBasis).toMonoidHom).comp lin

private theorem matrixAction_entry {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Group G]
    (e : I ≃ J) (R : G →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)) (g : G) (i j : I) :
    (matrixAction e R g).val i j = R g (basisVector (e j)) (e i) := by
  change (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun J ℂ).toBasis
    (R g).toLinearEquiv.toLinearMap) (e i) (e j) = _
  simp [LinearMap.toMatrixAlgEquiv_apply,basisVector]

/-- The projective generators of any complex modular category act through
the finite modular group at the categorical twist level. The Hopf matrix
is unnormalized. No choice of anomaly root occurs in the projective action. -/
theorem exists_ribbon_projective_congruence :
    ∃ ψ : SL(2,ZMod N) →* PGL(L,ℂ),
      ψ (inversion (ZMod N)) = ProjGenLinGroup.mk (ribbonHopfGL r hm) ∧
      ψ (upper 1) = ProjGenLinGroup.mk (ribbonTranslationGL r) := by
  let : Nonempty L := ⟨fusionUnitClass (C:=A) ℂ⟩
  let := fusionCategory_center ℂ A
  let : Finite M := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite M
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  let hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have compat (X : A) : r.θ.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X := rfl
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  let e := braidedPairEquiv r p hs sep u hu
  let R := centerModularRepresentation p hs u hu
  let Z := matrixAction e R
  let D := ∑ i : L, pivotalDimension ℂ p i.rep ^ 2
  let s := ribbonHopfGL r hm
  let t := ribbonTranslationGL r
  let c := (Units.mk0 D (sphericalGlobalDimension_ne_zero p hs))⁻¹
  let sb : GL₁ := GeneralLinearGroup.scalar L c * Units.map (Complex.conjAe.toRingEquiv.toRingHom.mapMatrix.toMonoidHom) s
  have sb_entry (i j : L) : sb.val i j = D⁻¹ * conj (s.val i j) := by
    change ((Matrix.scalar L (D⁻¹) * s.val.map conj) i j) = _
    rw [Matrix.scalar_apply,Matrix.diagonal_mul]
    rfl
  have zS : Z ModularGroup.S = kroneckerGL (s,sb) := by
    apply Units.ext
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [show Z = _ from rfl,matrixAction_entry]
    refine ((exists_center_modular_representation p hs u hu).choose_spec.1 (e (k,l)) (e (i,j))).trans ?_
    change u.sMatrix ℂ (braidedPairLabel r sep (k,l)) (braidedPairLabel r sep (i,j)) / D =
      s.val i k * sb.val j l
    rw [braidedPair_sMatrix p r compat u hu hs sep,sb_entry,sMatrix_swap r k i,sMatrix_swap r l j]
    change _ / D = r.sMatrix ℂ i k * (D⁻¹ * conj (r.sMatrix ℂ j l))
    ring
  have zT : Z ModularGroup.T = kroneckerGL (t,t⁻¹) := by
    apply Units.ext
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [show Z = _ from rfl,matrixAction_entry]
    refine ((exists_center_modular_representation p hs u hu).choose_spec.2 (basisVector (e (k,l))) (e (i,j))).trans ?_
    change (twistScalar ℂ u (braidedPairLabel r sep (i,j)))⁻¹ * basisVector (e (k,l)) (e (i,j)) =
      diagonal (fun v => (twistScalar ℂ r v)⁻¹) i k * diagonal (twistScalar ℂ r) j l
    rw [braidedPairLabel_twist r p compat sep u hu]
    simp only [basisVector,PiLp.single_apply,e.injective.eq_iff,Prod.mk.injEq,
      Matrix.diagonal_apply,_root_.mul_inv_rev,inv_inv]
    by_cases a : i=k <;> by_cases b : j=l <;> simp [a,b,mul_comm]
  let K := (kroneckerGL (I:=L) (J:=L) (K:=ℂ)).range
  have lands : ∀ g, Z g ∈ K := by
    have all : (⊤ : Subgroup SL(2,ℤ)) ≤ K.comap Z := by
      rw [←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
      rintro g (rfl|h)
      · exact ⟨(s,sb),zS.symm⟩
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨(t,t⁻¹),zT.symm⟩
    exact fun g => all (Subgroup.mem_top g)
  let Z' := Z.codRestrict K lands
  let Ψ := projectiveKroneckerFactor.comp Z'
  have ker : CongruenceSubgroup.Gamma N ≤ Ψ.ker := by
    intro g hg
    have lev := braidedPairTwistLevel r p compat sep u hu hs
    have trivial : R g = 1 := centerCongruenceKernel p hs u hu (lev.symm ▸ hg)
    have eq : Z' g = 1 := by
      apply Subtype.ext
      change matrixAction e R g = _
      apply Units.ext
      ext i j
      rw [matrixAction_entry,trivial]
      change basisVector (e j) (e i) = (1 : Matrix (L×L) (L×L) ℂ) i j
      simp [basisVector,PiLp.single_apply,e.injective.eq_iff,Matrix.one_apply]
    change projectiveKroneckerFactor (Z' g) = 1
    rw [eq,map_one]
  obtain ⟨ψ,desc⟩ := exists_congruence_descent Ψ ker
  refine ⟨ψ,?_,?_⟩
  · rw [←reduction_inversion,desc]
    change projectiveKroneckerFactor (Z' ModularGroup.S) = _
    rw [show Z' ModularGroup.S = kroneckerGL.rangeRestrict (s,sb) from Subtype.ext zS]
    exact projectiveKroneckerFactor_apply _ _
  · rw [←reduction_translation,desc]
    change projectiveKroneckerFactor (Z' ModularGroup.T) = _
    rw [show Z' ModularGroup.T = kroneckerGL.rangeRestrict (t,t⁻¹) from Subtype.ext zT]
    exact projectiveKroneckerFactor_apply _ _

/-- The projective modular representation on simple labels, obtained by
pulling back the action of the finite modular group. -/
def ribbonProjectiveRepresentation : SL(2,ℤ) →* PGL(L,ℂ) :=
  (exists_ribbon_projective_congruence r hm).choose.comp (reduction N)

@[simp] theorem ribbonProjectiveRepresentation_S :
    ribbonProjectiveRepresentation r hm ModularGroup.S = ProjGenLinGroup.mk (ribbonHopfGL r hm) := by
  simp only [ribbonProjectiveRepresentation,MonoidHom.comp_apply,reduction_inversion]
  exact (exists_ribbon_projective_congruence r hm).choose_spec.1

@[simp] theorem ribbonProjectiveRepresentation_T :
    ribbonProjectiveRepresentation r hm ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGL r) := by
  simp only [ribbonProjectiveRepresentation,MonoidHom.comp_apply,reduction_translation]
  exact (exists_ribbon_projective_congruence r hm).choose_spec.2

/-- The two categorical generators characterize the projective representation uniquely. -/
theorem ribbonProjectiveRepresentation_unique (ψ : SL(2,ℤ) →* PGL(L,ℂ))
    (hs : ψ ModularGroup.S = ProjGenLinGroup.mk (ribbonHopfGL r hm))
    (ht : ψ ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGL r)) :
    ψ = ribbonProjectiveRepresentation r hm := by
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  rintro g (rfl|h)
  · exact hs.trans (ribbonProjectiveRepresentation_S r hm).symm
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact ht.trans (ribbonProjectiveRepresentation_T r hm).symm

/-- The projective order of translation is the common period of the simple
twists, since the vacuum twist fixes the scalar of a projectively trivial power. -/
theorem projective_translation_pow_eq_one_iff (m : ℕ) :
    (ProjGenLinGroup.mk (ribbonTranslationGL r)) ^ m = 1 ↔ N ∣ m := by
  rw [←map_pow,ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar,ribbonTwistLevel_dvd_iff]
  have scalar_iff (a : ℂˣ) : GeneralLinearGroup.scalar L a = ribbonTranslationGL r ^ m ↔
      ∀ i, (a : ℂ) = ((twistScalar ℂ r i) ^ m)⁻¹ := by
    rw [Units.ext_iff,Units.val_pow_eq_pow_val,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply]
    change Matrix.diagonal (fun _ : L => (a:ℂ)) = (Matrix.diagonal (fun i => (twistScalar ℂ r i)⁻¹))^m ↔ _
    simp only [Matrix.diagonal_pow,Matrix.diagonal_injective.eq_iff,funext_iff,Pi.pow_apply,inv_pow]
  constructor
  · rintro ⟨a,ha⟩
    have h := (scalar_iff a).mp ha
    let v := fusionUnitClass (C:=A) ℂ
    have unit : twistScalar ℂ r v = 1 := twistScalar_eq_one_of_occurs ℂ r (𝟙_ A)
      (twist_tensorUnit r.toBraidingTwist) v (by
        rw [(Linear.homCongr ℂ (Iso.refl v.rep) (fusionUnitClassRepIso (C:=A) ℂ).symm).finrank_eq,
          finrank_endomorphism_simple_eq_one]; decide)
    have a1 : (a : ℂ) = 1 := by simpa only [unit,one_pow,inv_one] using h v
    exact fun i => inv_eq_one.mp ((h i).symm.trans a1)
  · intro h
    exact ⟨1,(scalar_iff 1).mpr (fun i => by simp [h i])⟩

/-- The principal congruence subgroups in the projective kernel have
exactly the levels divisible by the categorical twist level. -/
theorem ribbon_projective_gamma_le_ker_iff (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (ribbonProjectiveRepresentation r hm).ker ↔ N ∣ m := by
  constructor
  · intro inclusion
    have h : ModularGroup.T^m ∈ CongruenceSubgroup.Gamma m := by
      simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (m : ℤ) (m : ℤ) (dvd_refl _)
    have fixed := inclusion h
    rwa [MonoidHom.mem_ker,map_pow,ribbonProjectiveRepresentation_T,
      projective_translation_pow_eq_one_iff] at fixed
  · intro divides g hg
    have red : reduction N g = 1 := gamma_le_of_dvd divides hg
    simp only [MonoidHom.mem_ker,ribbonProjectiveRepresentation,MonoidHom.comp_apply,red,map_one]

/-- The projective image is finite with order bounded by the size of the finite modular group. -/
theorem ribbon_projective_range_finite :
    Finite (ribbonProjectiveRepresentation r hm).range ∧
      Nat.card (ribbonProjectiveRepresentation r hm).range ≤ Nat.card SL(2,ZMod N) :=
  range_card_le_of_gamma_le_ker _ ((ribbon_projective_gamma_le_ker_iff r hm N).mpr (dvd_refl _))

/-- Every linear lift of the categorical projective generators acts by
a scalar matrix on the principal subgroup at the twist level. -/
theorem ribbon_linearLift_scalar_on_gamma (ρ : SL(2,ℤ) →* GL₁)
    (hs : ProjGenLinGroup.mk (ρ ModularGroup.S) = ProjGenLinGroup.mk (ribbonHopfGL r hm))
    (ht : ProjGenLinGroup.mk (ρ ModularGroup.T) = ProjGenLinGroup.mk (ribbonTranslationGL r))
    {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) :
    ∃ a : ℂˣ, ρ g = GeneralLinearGroup.scalar L a := by
  have unique := ribbonProjectiveRepresentation_unique r hm (ProjGenLinGroup.mk.comp ρ) hs ht
  have h := (ribbon_projective_gamma_le_ker_iff r hm _).mpr (dvd_refl _) hg
  rw [←unique] at h
  change ProjGenLinGroup.mk (ρ g) = 1 at h
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at h
  exact h.imp (fun _ eq => eq.symm)

end CatLib.FusionCenter
