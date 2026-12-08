module

public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.Trace
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import CatLib.Modular.OrderTwoRows
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # Hopf-link characters of a ribbon fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private theorem partial_right_outer (p : PivotalStructure C) {A B Y : C} (f : A ⟶ B)
    (m : B ⊗ Y ⟶ B ⊗ Y) (g : B ⟶ A) :
    pivotalPartialRight p (f ▷ Y ≫ m ≫ g ▷ Y) = f ≫ pivotalPartialRight p m ≫ g := by
  let E := (Yᘁ : C)
  let u := η_ Y E
  let v := pivotalCap p Y
  calc
    _ = 𝟙 A ⊗≫ (A ◁ u ≫ f ▷ (Y ⊗ E)) ⊗≫ m ▷ E ⊗≫
      (g ▷ (Y ⊗ E) ≫ A ◁ v) ⊗≫ 𝟙 A := by dsimp only [pivotalPartialRight,E,u,v]; monoidal
    _ = _ := by rw [whisker_exchange,← whisker_exchange g v]; dsimp only [pivotalPartialRight,E,u,v]; monoidal

private theorem partial_right_left (p : PivotalStructure C) (X : C) {A Y : C} (m : A ⊗ Y ⟶ A ⊗ Y) :
    pivotalPartialRight p ((α_ X A Y).hom ≫ X ◁ m ≫ (α_ X A Y).inv) = X ◁ pivotalPartialRight p m := by
  unfold pivotalPartialRight
  monoidal

variable [BraidedCategory C]

omit [RigidCategory C] in
private theorem doubleBraiding_reassociate (A X Y : C) :
    (α_ A X Y).hom ≫ (doubleBraiding A (X ⊗ Y)).hom ≫ (α_ A X Y).inv =
      (β_ A X).hom ▷ Y ≫ ((α_ X A Y).hom ≫ X ◁ (doubleBraiding A Y).hom ≫ (α_ X A Y).inv) ≫
        (β_ X A).hom ▷ Y := by
  simp [doubleBraiding,Category.assoc, whiskerLeft_comp]

end Rigid

section Fusion
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
  (r : RibbonStructure C)

/-- The unnormalized Hopf-link trace on arbitrary objects. -/
def hopfTrace (A X : C) : ℂ := ribbonTrace ℂ r (A ⊗ X) (doubleBraiding A X).hom

/-- Closing the right strand first gives the scalar ribbon trace of the
endomorphism left on the other strand. -/
theorem ribbonTrace_partialRight {X Y : C} (m : X ⊗ Y ⟶ X ⊗ Y) :
    ribbonTrace ℂ r (X ⊗ Y) m =
      ribbonTrace ℂ r X (pivotalPartialRight r.toBraidingTwist.toPivotal m) := by
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  exact trace_partial_right r.toBraidingTwist.toPivotal m

/-- The simple strand `A` turns the partial trace over `Y` into a scalar.
Closing the remaining strand identifies it as the normalized Hopf-link entry. -/
theorem hopfTrace_tensor (A : C) [Simple A] (X Y : C) :
    hopfTrace r A (X ⊗ Y) * ribbonTrace ℂ r A (𝟙 A) = hopfTrace r A X * hopfTrace r A Y := by
  let p := r.toBraidingTwist.toPivotal
  let m := (doubleBraiding A Y).hom
  obtain ⟨s,hs⟩ := endomorphism_simple_eq_smul_id ℂ (pivotalPartialRight p m)
  have traceY : hopfTrace r A Y = s * ribbonTrace ℂ r A (𝟙 A) := by
    rw [hopfTrace,ribbonTrace_partialRight,← hs,map_smul]; rfl
  have conj := r.trace_conjugate (α_ A X Y).symm (doubleBraiding A (X ⊗ Y)).hom
  change r.trace ((α_ A X Y).hom ≫ _ ≫ (α_ A X Y).inv) = _ at conj
  rw [doubleBraiding_reassociate] at conj
  have unwrap := (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm conj).symm
  change hopfTrace r A (X ⊗ Y) = ribbonTrace ℂ r _ _ at unwrap
  rw [ribbonTrace_partialRight,partial_right_outer,partial_right_left] at unwrap
  change hopfTrace r A (X ⊗ Y) =
    ribbonTrace ℂ r (A ⊗ X) ((β_ A X).hom ≫ X ◁ pivotalPartialRight p m ≫ (β_ X A).hom) at unwrap
  rw [← hs,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul,map_smul] at unwrap
  change hopfTrace r A (X ⊗ Y) = s * hopfTrace r A X at unwrap
  rw [unwrap,traceY]; ring

omit [Abelian C] [Linear ℂ C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] in
private theorem doubleBraiding_natural_right (A : C) {X Y : C} (f : X ⟶ Y) :
    A ◁ f ≫ (doubleBraiding A Y).hom = (doubleBraiding A X).hom ≫ A ◁ f := by
  simp [doubleBraiding]

/-- The trace depends only on the isomorphism class of the second color. -/
theorem hopfTrace_iso (A : C) {X Y : C} (e : X ≅ Y) : hopfTrace r A X = hopfTrace r A Y := by
  let v := whiskerLeftIso A e
  have eq : v.inv ≫ (doubleBraiding A X).hom ≫ v.hom = (doubleBraiding A Y).hom := by
    change (A ◁ e.inv) ≫ (doubleBraiding A X).hom ≫ (A ◁ e.hom) = _
    rw [← doubleBraiding_natural_right,← Category.assoc,← whiskerLeft_comp,Iso.inv_hom_id,
      whiskerLeft_id,Category.id_comp]
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
    (eq ▸ r.trace_conjugate v (doubleBraiding A X).hom)).symm

variable [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The second color of a Hopf link decomposes into simple labels with
their ordinary tensor-category multiplicities. -/
theorem hopfTrace_sum_simples (A X : C) : hopfTrace r A X =
    ∑ i : SimpleClass C, (Module.finrank ℂ (i.rep ⟶ X):ℂ) * hopfTrace r A i.rep := by
  obtain ⟨n,V,simples,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) X
  let (j : Fin n) : Simple (V j) := simples j
  let inc (j : Fin n) := biproduct.ι V j ≫ e.inv
  let pr (j : Fin n) := e.hom ≫ biproduct.π V j
  have total : ∑ j, pr j ≫ inc j = 𝟙 X := by
    simp only [inc,pr,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]; rw [← Preadditive.sum_comp,biproduct.total]; simp
  let m := (doubleBraiding A X).hom
  have decomp : m = ∑ j, ((A ◁ pr j) ≫ (A ◁ inc j)) ≫ m := by
    simp only [← Preadditive.sum_comp,← whiskerLeft_comp,← whiskerLeft_sum,total,whiskerLeft_id,Category.id_comp]
  rw [← sum_simple_weights ℂ e (fun i => hopfTrace r A i.rep)]
  unfold hopfTrace
  change ribbonTrace ℂ r _ m = _
  rw [decomp,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have split : inc j ≫ pr j = 𝟙 _ := by simp [inc,pr]
  have eq : ((A ◁ inc j) ≫ m) ≫ (A ◁ pr j) = (doubleBraiding A (V j)).hom := by
    dsimp only [m]
    rw [doubleBraiding_natural_right,Category.assoc,← whiskerLeft_comp,split,whiskerLeft_id,Category.comp_id]
  rw [Category.assoc]
  have cyclic := r.trace_cyclic (A ◁ pr j) ((A ◁ inc j) ≫ m)
  rw [eq] at cyclic
  exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm cyclic).trans
    (hopfTrace_iso r A (SimpleClass.repOfIso (V j)).symm)

omit [Fintype (SimpleClass C)] in
/-- The ribbon dimension of every simple is nonzero. -/
theorem ribbonDimension_ne_zero (i : SimpleClass C) : ribbonTrace ℂ r i.rep (𝟙 i.rep) ≠ 0 := by
  change quantumDimension ℂ ((𝟙 i.rep) ≫ r.toBraidingTwist.toPivotal.iso.hom.app i.rep) ≠ 0
  rw [Category.id_comp]
  exact simple_quantumDimension_ne_zero (X := i.rep) ℂ (r.toBraidingTwist.toPivotal.iso.app i.rep)

/-- Every normalized categorical S-row is a Grothendieck-ring character.
The construction applies even to a degenerate ribbon fusion category. -/
def hopfLinkCharacter (i : SimpleClass C) : GrothendieckRing C →+* ℂ := by
  let a := i.rep
  let d := ribbonTrace ℂ r a (𝟙 a)
  let χ (X : C) := hopfTrace r a X / d
  have nz : d ≠ 0 := ribbonDimension_ne_zero r i
  apply GrothendieckRing.lift χ (fun e => congrArg (· / d) (hopfTrace_iso r a e))
  · intro E h
    dsimp only [χ]
    rw [← add_div,hopfTrace_sum_simples r a E.X₂,hopfTrace_sum_simples r a E.X₁,
      hopfTrace_sum_simples r a E.X₃]
    simp only [fusion_hom_finrank_shortExact ℂ _ E h,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  · intro X Y
    dsimp only [χ]
    field_simp [nz]
    exact hopfTrace_tensor r a X Y
  · dsimp only [χ]
    apply (div_eq_one_iff_eq nz).mpr
    have unit : (doubleBraiding a (𝟙_ C)).hom = 𝟙 _ := by simp [doubleBraiding]
    change ribbonTrace ℂ r _ _ = _
    rw [unit]
    have eq := r.trace_conjugate (ρ_ a) (𝟙 _)
    have tr : r.trace (𝟙 (a ⊗ 𝟙_ C)) = r.trace (𝟙 a) := by simpa using eq.symm
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm tr

/-- Evaluating the character on a simple class gives its normalized S-entry. -/
theorem hopfLinkCharacter_simple (i j : SimpleClass C) :
    hopfLinkCharacter r i (GrothendieckRing.of j.rep) = r.sMatrix ℂ i j / ribbonTrace ℂ r i.rep (𝟙 i.rep) := by
  unfold hopfLinkCharacter
  rw [GrothendieckRing.lift_of]
  rfl

/-- The balancing identity expressed entirely in fusion multiplicities,
simple twists, and simple dimensions. -/
theorem sMatrix_balancing_sum (i j : SimpleClass C) :
    twistScalar ℂ r i * twistScalar ℂ r j * r.sMatrix ℂ i j =
      ∑ l : SimpleClass C, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ) *
        twistScalar ℂ r l * ribbonTrace ℂ r l.rep (𝟙 l.rep) := by
  rw [twist_mul_sMatrix]
  simpa [fusionMultiplicity] using ribbonTrace_twist_pow ℂ r (i.rep ⊗ j.rep) 1

/-- The spherical dimension character evaluated on the transpose of a
fusion matrix. -/
theorem dual_fusion_dimension_sum (i l : SimpleClass C) :
    (∑ j : SimpleClass C, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ) *
      ribbonTrace ℂ r j.rep (𝟙 j.rep)) =
      ribbonTrace ℂ r i.rep (𝟙 i.rep) * ribbonTrace ℂ r l.rep (𝟙 l.rep) := by
  let p := r.toBraidingTwist.toPivotal
  have dim (X : C) : ribbonTrace ℂ r X (𝟙 X) = pivotalDimension ℂ p X := by
    change quantumDimension ℂ (𝟙 X ≫ p.iso.hom.app X) = _
    rw [Category.id_comp]; rfl
  have dual : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (r.isSpherical i.rep).symm
  simp_rw [dim]
  rw [← dual,← pivotalDimension_tensor,pivotalDimension_sum_simples]
  apply Finset.sum_congr rfl
  intro j _
  have tr := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℕ => M j l)
    (fusionMatrix_rightDual ℂ i.rep)
  exact congrArg (fun n : ℕ => (n:ℂ) * pivotalDimension ℂ p j.rep) tr.symm

/-- Multiplication by the twist-weighted dimension vector evaluates on the
Hopf-link character of `i` as the Gauss sum divided by the twist of `i`. -/
theorem sMatrix_twist_dimension_sum (i : SimpleClass C) :
    twistScalar ℂ r i * (∑ j : SimpleClass C,
      r.sMatrix ℂ i j * twistScalar ℂ r j * ribbonTrace ℂ r j.rep (𝟙 j.rep)) =
      (∑ l : SimpleClass C, twistScalar ℂ r l * ribbonTrace ℂ r l.rep (𝟙 l.rep)^2) *
        ribbonTrace ℂ r i.rep (𝟙 i.rep) := by
  let d (l : SimpleClass C) := ribbonTrace ℂ r l.rep (𝟙 l.rep)
  let t := twistScalar ℂ r
  let n (j l : SimpleClass C) := (fusionMultiplicity ℂ i.rep j.rep l.rep : ℂ)
  calc
    _ = ∑ j, (t i * t j * r.sMatrix ℂ i j) * d j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [t,d]; ring
    _ = ∑ j, ∑ l, t l * d l * (n j l * d j) := by
      apply Finset.sum_congr rfl; intro j _
      rw [show t i * t j * r.sMatrix ℂ i j = ∑ l, n j l*t l*d l from sMatrix_balancing_sum r i j,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l, (t l * d l) * (d i * d l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.mul_sum,show (∑ j, n j l * d j) = d i*d l from dual_fusion_dimension_sum r i l]
    _ = _ := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _; dsimp [t,d]; ring

end Fusion
end CatLib.FusionCenter
