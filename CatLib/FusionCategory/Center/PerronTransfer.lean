module

public import CatLib.FusionCategory.Sphericalization.GaloisComparison
public import CatLib.FusionCategory.Center.PositiveCharacter

/-! # Positive character values on the Perron constituent of the induced unit -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter SelfDualSphericalization CharacterProjector
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

/-- Each character is strictly positive on the Perron constituent of
the induced unit. This is equation (3.5) before taking the signed quotient. -/
theorem perron_transfer_positive {A : Type*} [Category* A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (p : PivotalStructure A) (hs : p.IsSpherical) (sd : SelfDualSimples A)
    (f : GrothendieckRing A →+* ℝ) (hf : ∀ i : SimpleClass A,0<f (GrothendieckRing.of i.rep))
    (B : SimpleClass (Center A)) (hb : InducedUnit.HasTransferCharacter p B.rep (Complex.ofRealHom.comp f))
    (db : pivotalDimension ℂ p B.rep.1=(∑ i : SimpleClass A,pivotalDimension ℂ p i.rep^2) /
      codegree (Complex.ofRealHom.comp f)) (χ : GrothendieckRing A →+* ℂ) :
    ∃ r : ℝ, 0<r ∧ χ (GrothendieckRing.of B.rep.1)=(r:ℂ) := by
  let F := Complex.ofRealHom.comp f
  let D := ∑ i : SimpleClass A,pivotalDimension ℂ p i.rep^2
  obtain ⟨b,da,v⟩ := InducedUnit.exists_transfer_constituent p hs sd χ
  obtain ⟨g,ng,eg⟩ := v
  obtain ⟨h,nh,eh⟩ := hb
  have sym := transfer_evaluation_symmetry p b.1.rep B.rep ng nh (eg B.rep.1) (eh b.1.rep.1)
  have posY := ModularDimension.character_positive f hf b.1.rep.1 (fun hz => ng (by
    simpa [hz] using (Category.id_comp g).symm))
  have vals (ψ : GrothendieckRing A →+* ℂ) := InducedUnit.codegree_positive ψ
    (fun i => congrArg ψ (GrothendieckRing.of_iso (sd i).some.symm))
  have real (ψ : GrothendieckRing A →+* ℂ) : ((codegree ψ).re:ℂ)=codegree ψ :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (vals ψ).2)
  refine ⟨f (GrothendieckRing.of b.1.rep.1)*(codegree χ).re/(codegree F).re,
    div_pos (mul_pos posY (vals χ).1) (vals F).1,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_mul,real,real]
  change χ _*pivotalDimension ℂ p b.1.rep.1=F _*pivotalDimension ℂ p B.rep.1 at sym
  rw [da,db] at sym
  change χ _*(D/codegree χ)=F _*(D/codegree F) at sym
  have nd : D≠0 := sphericalGlobalDimension_ne_zero p hs
  have nz (ψ : GrothendieckRing A →+* ℂ) : codegree ψ≠0 := fun h => (vals ψ).1.ne' (congrArg Complex.re h)
  apply (eq_div_iff (nz F)).mpr
  field_simp [nz,nd] at sym
  exact sym.trans (mul_comm ..)

end CatLib
