/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:09:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkCover
public import CatLib.FusionCategory.Frobenius.MarkedRows

/-! # Every marked image has an integral decomposition into pure pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

def key (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R) [S.tensor.obj.Monoidal]
    (L : I → D) (s : Words I) :=
  ((layout S L s).x,(layout S L s).y)

include h in
theorem key_hom (s : Words I) :
    (lattice S l).sizes w (leaf (key S L s)) s (layout S L s).iso.hom ≤ 1 := by
  rw [size]
  let A := layout S L s
  let B := layout S L (leaf (key S L s))
  have eq : B.map A (𝟙 _) (𝟙 _) = A.iso.hom := by
    change 𝟙 _ ≫ S.tensor.obj.map (𝟙 _) ≫ A.iso.hom = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.id_comp]
  rw [← eq]
  exact (B.map_le A l w _ _).trans (mul_le_one' (h.id _) (h.id _))

include h in
theorem key_inv (s : Words I) :
    (lattice S l).sizes w s (leaf (key S L s)) (layout S L s).iso.inv ≤ 1 := by
  rw [size]
  let A := layout S L s
  let B := layout S L (leaf (key S L s))
  have eq : A.map B (𝟙 _) (𝟙 _) = A.iso.inv := by
    change A.iso.inv ≫ S.tensor.obj.map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rw [← eq]
  exact (A.map_le B l w _ _).trans (mul_le_one' (h.id _) (h.id _))

theorem unitSums : (norm S P hp hw hz hd h).UnitSums :=
  P.unitSums hw (pow_ne_zero 2 hz) (by rw [map_pow,sq]; exact mul_le_one' hd hd)
    (Exterior.word_lattice S hp hw h)

abbrev pureObj (L : I → D) (i : FusionTree I × FusionTree I) :=
  T.tensor.obj.obj ((base e).obj (i.1.obj L),mop ((base e).obj (i.2.obj L)))

def pureMark (i : FusionTree I × FusionTree I) :
    SourceMark (forget S T e P) (pureObj T e L i) :=
  ⟨P.embed (leaf i),(ExteriorFunctor.compare S T (base e)).app (i.1.obj L,mop (i.2.obj L))⟩

local notation "G" => ExteriorFunctor.functor S T (base e)

theorem covers :
    SourceMark.Covers (norm S P hp hw hz hd h) (pureMark S T e P) := by
  intro X x
  let a := P.layout x.src
  let b := a.relabel (M := line S L) (key S L) (fun s => (layout S L s).iso)
  let u := (fun i => (pureMark S T e P i).iso)
  let z := (BlockFrame.image b (G) x.iso).relabel (M := pureObj T e L) id (fun i => (u i).symm)
  refine ⟨z,?_,?_⟩
  · intro i
    let f : (pureMark S T e P (z.label i)).src ⟶ x.src :=
      InducedCategory.homMk (b.ι i)
    refine ⟨f,SumFrame.column_bound a i (t := leaf (key S L (a.label i))) _
      (key_hom S h (a.label i)),?_⟩
    change (G).map (b.ι i) ≫ x.iso.hom =
      (u (b.label i)).hom ≫ (u (b.label i)).inv ≫ (G).map (b.ι i) ≫ x.iso.hom
    rw [Iso.hom_inv_id_assoc]
  · intro i
    let f : x.src ⟶ (pureMark S T e P (z.label i)).src :=
      InducedCategory.homMk (b.π i)
    refine ⟨f,SumFrame.row_bound a i (t := leaf (key S L (a.label i))) _
      (key_inv S h (a.label i)),?_⟩
    change (G).map (b.π i) ≫ (u (b.label i)).hom =
      x.iso.hom ≫ (x.iso.inv ≫ (G).map (b.π i)) ≫ (u (b.label i)).hom
    rw [Category.assoc,Iso.hom_inv_id_assoc]

end CatLib.Frobenius.CentralLift
