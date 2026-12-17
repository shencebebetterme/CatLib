/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:47:40 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.FiniteSearch
public import CatLib.TensorCategory.Unitary.PseudoUnitary

/-! # Spherical structures and sign gauges on the sphericalization

A spherical pivot differs from the normalized comparison on each simple
object by one sign. Its naturality and tensor compatibility force each
fusion channel to have their product as eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open SelfDualSphericalization (signInt)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem pivot_sign (p : PivotalStructure C) (hs : p.IsSpherical) (i : SimpleClass C) :
    ∃ b : Bool, p.iso.hom.app i.rep = (signInt b : ℂ) • (lift C i.rep).1.hom := by
  let t := (lift C i.rep).1
  have bs : Balanced (p.iso.app i.rep) := by
    change p.dim i.rep = leftQuantumTrace (rightAdjointMate (p.iso.inv.app i.rep))
    exact (hs i.rep).trans (congrArg leftQuantumTrace
      (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) i.rep))
  have bt : Balanced t := balanced_simple i.rep
  have sq : quantumDimension ℂ (p.iso.hom.app i.rep)^2 = quantumDimension ℂ t.hom ^2 := by
    change quantumDimension ℂ (p.iso.app i.rep).hom ^ 2 = quantumDimension ℂ t.hom ^ 2
    rw [←squaredNorm_of_balanced ℂ bs,←squaredNorm_of_balanced ℂ bt,squaredNormOfIso_independent ℂ _ t]
  let : Simple ((𝟭 C).obj i.rep) := inferInstanceAs (Simple i.rep)
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (p.iso.hom.app i.rep ≫ t.inv)
  have eq : c • t.hom = p.iso.hom.app i.rep := by simpa [Category.assoc] using hc =≫ t.hom
  have dim : quantumDimension ℂ (p.iso.hom.app i.rep) = c * quantumDimension ℂ t.hom := by
    rw [←eq]; exact map_smul (quantumDimensionLinear ℂ _) _ _
  have sign : c^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (simple_quantumDimension_ne_zero ℂ t))
    simpa [dim,mul_pow] using sq
  rcases sq_eq_one_iff.mp sign with h|h
  · exact ⟨false,by simpa [signInt,h] using eq.symm⟩
  · exact ⟨true,by simpa [signInt,h] using eq.symm⟩

private theorem wrongEigenvalue_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (z w : ℂ) (ne : z ≠ w) (scalar : ∀ f, T f = z • f) :
    Module.finrank ℂ (T.eigenspace w)=0 := by
  have bot : T.eigenspace w = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    have h := (scalar f).symm.trans (Module.End.mem_eigenspace_iff.mp hf)
    exact (smul_eq_zero.mp (show (z-w) • f = 0 by rw [sub_smul,h,sub_self])).resolve_left (sub_ne_zero.mpr ne)
  rw [bot, finrank_bot]

/-- Re-signing the chosen positive lifts by the signs of any spherical
pivot saturates the signed multiplication in every tensor channel. -/
theorem sphericalPivot_signedGauge (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ b : SimpleClass C → Bool, b (fusionUnitClass ℂ) = false ∧
      (∀ i, b (fusionDualClass ℂ i) = b i) ∧
      (∀ i, pivotalDimension ℂ p i.rep = (signInt (b i) : ℂ) * simpleDimension C i) ∧
      ∀ i j l, signInt (b i) * signInt (b j) * signInt (b l) * signedCoefficient C i j l =
        (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) := by
  choose b value using pivot_sign p hs
  let s (i : SimpleClass C) := lift C i.rep
  let v (i : SimpleClass C) : ℂ := signInt (b i)
  have invol (i : SimpleClass C) : v i * v i=1 := by cases h : b i <;> norm_num [v,signInt,h]
  have dim (i : SimpleClass C) : pivotalDimension ℂ p i.rep = v i * simpleDimension C i := by
    change quantumDimensionLinear ℂ _ (p.iso.hom.app i.rep) = _
    rw [value i,map_smul]
    rfl
  have unit : v (fusionUnitClass ℂ) = 1 := by
    have h := dim (fusionUnitClass ℂ)
    rw [simpleDimension_unit,mul_one] at h
    exact h.symm.trans ((congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p))
  have dual (i : SimpleClass C) : v (fusionDualClass ℂ i) = v i := by
    apply mul_right_cancel₀ (show simpleDimension C i ≠ 0 from simple_quantumDimension_ne_zero ℂ (lift C i.rep).1)
    have di : simpleDimension C (fusionDualClass ℂ i) = simpleDimension C i := simpleDimension_dual C i
    rw [←di,←dim,di,←dim]
    exact (pivotalDimension_dual_conj p i).trans (sphericalDimension_real p hs i.rep)
  have channel (i j l : SimpleClass C) (f : l.rep ⟶ i.rep ⊗ j.rep) :
      channelOperator (s l) ((s i).tensor (fourthDual_monoidal (C := C)) (s j)) f =
        (v i * v j * v l) • f := by
    let t := (s i).tensor (fourthDual_monoidal (C := C)) (s j)
    have natural := p.iso.hom.naturality f
    change f ≫ p.iso.hom.app (i.rep ⊗ j.rep) = p.iso.hom.app l.rep ≫ (doubleDual C).map f at natural
    have tensor : (((v i) • (s i).1.hom) ⊗ₘ ((v j) • (s j).1.hom)) =
        (v i * v j) • ((s i).1.hom ⊗ₘ (s j).1.hom) := by
      simp only [tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm]
    rw [p.tensor,value i,value j,value l] at natural
    change f ≫ (((v i • (s i).1.hom) ⊗ₘ (v j • (s j).1.hom)) ≫ _) =
      (v l • (s l).1.hom) ≫ _ at natural
    rw [tensor,Linear.smul_comp,Linear.comp_smul,Linear.smul_comp] at natural
    have eq : (v i*v j) • (f ≫ t.1.hom) =
      v l • ((s l).1.hom ≫ (doubleDual C).map f) := natural
    have h := eq =≫ t.1.inv
    simp only [Linear.smul_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
    change _ = v l • channelOperator (s l) t f at h
    calc
      _ = v l • (v l • channelOperator (s l) t f) := by rw [smul_smul,invol,one_smul]
      _ = _ := by rw [←h,smul_smul,mul_comm (v l)]
  refine ⟨b,?_,?_,dim,fun i j l => ?_⟩
  · cases h : b (fusionUnitClass ℂ) with
    | false => rfl
    | true => norm_num [v,signInt,h] at unit
  · intro i
    have h := dual i
    cases hi : b i <;> cases hd : b (fusionDualClass ℂ i) <;>
      first | rfl | norm_num [v,signInt,hi,hd] at h
  let T := channelOperator (s l) ((s i).tensor (fourthDual_monoidal (C:=C)) (s j))
  let z := v i*v j*v l
  have sc : ∀ f, T f = z • f := channel _ _ _
  have kill (c : Bool) (bad : z ≠ SphericalCover.signScalar c) :
      signMultiplicity C c i j l = 0 :=
    wrongEigenvalue_finrank T z _ bad sc
  have total := signMultiplicity_add C i j l
  change _ * _ * _ * ((signMultiplicity C false i j l : ℤ) - signMultiplicity C true i j l) =
    (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ)
  cases bi : b i <;> cases bj : b j <;> cases bl : b l <;>
    norm_num [signInt,bi,bj,bl] <;>
    first
    | have h := kill true (by norm_num [z,v,bi,bj,bl,signInt,SphericalCover.signScalar]); omega
    | have h := kill false (by norm_num [z,v,bi,bj,bl,signInt,SphericalCover.signScalar]); omega

/-- A spherical structure supplies a saturating gauge in every numbering. -/
theorem saturated_tensor_of_spherical {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (spherical : AdmitsSphericalStructure C) : SignedTensorSearch.Saturated (categoryTable ℂ e) (signedTensor e) := by
  obtain ⟨p,hs⟩ := spherical
  obtain ⟨b,_,_,_,gauge⟩ := sphericalPivot_signedGauge p hs
  exact ⟨b ∘ e,fun i j k => gauge (e i) (e j) (e k)⟩

/-- Sphericity in terms of the unnumbered signed fusion rules, with the
positive lift of the tensor unit and matching signs on dual simples. -/
theorem spherical_iff_dualCompatible_signedGauge :
    AdmitsSphericalStructure C ↔ ∃ b : SimpleClass C → Bool, b (fusionUnitClass ℂ) = false ∧
      (∀ i, b (fusionDualClass ℂ i) = b i) ∧
      ∀ i j l, signInt (b i) * signInt (b j) * signInt (b l) * signedCoefficient C i j l =
        (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) := by
  constructor
  · rintro ⟨p,hs⟩
    obtain ⟨b,hu,hd,_,gauge⟩ := sphericalPivot_signedGauge p hs
    exact ⟨b,hu,hd,gauge⟩
  · rintro ⟨b,_,_,gauge⟩
    exact spherical_of_resigned C b gauge

/-- Lemma 3.3. Sphericity is equivalent to saturation of the actual signed
fusion tensor up to a single choice of basis signs. -/
theorem spherical_iff_saturated_tensor {r : ℕ} (e : Fin r ≃ SimpleClass C) :
    AdmitsSphericalStructure C ↔ SignedTensorSearch.Saturated (categoryTable ℂ e) (signedTensor e) :=
  ⟨saturated_tensor_of_spherical e,spherical_of_saturated_tensor e⟩

end CatLib.IntrinsicSphericalization
