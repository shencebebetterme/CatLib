/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:41 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardDiagramChange
public import CatLib.FusionCategory.Morita.PicardPresentation
public import CatLib.FusionCategory.Morita.BrauerPicardPasting
public import CatLib.FusionCategory.Morita.BrauerPicardInterpolation
public import CatLib.AlgebraicTopology.CategoricalGroup.Related

/-! # Interpolation of positive diagrams

A balanced product is positive as soon as its multiplication arrow
comes from a module equivalence. Thus a Brauer–Picard interpolation
whose edge comparisons lift to module equivalences is already positive
on every triangle, including the mixed ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
open Functor.LaxMonoidal
open BrauerPicard (ofProduct)
open scoped CategoryTheory.Prod Classical MonoidalLeftAction
attribute [local instance] positiveMonoidal toBrauerPicardMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

namespace IsModuleProduct
variable {M N L M' N' L' : PicardModule k C}
    {T : PositivePairing M N L} {U : PositivePairing M' N' L'}
local notation "F" => toBrauerPicard k C

omit [CharZero k] in
/-- The compatibility of the right lineator with the balancing
is invariant under a balanced bilinear isomorphism. -/
theorem of_equivalent {V : PositivePairing M N L}
    (hv : IsModuleProduct.{u,u+1} V) (h : T.IsEquivalent V) :
    IsModuleProduct.{u,u+1} T := by
  obtain ⟨i,w⟩ := h
  intro m X n
  apply (cancel_mono ((BalancedBifunctor.forget.mapIso i).app (m,X ⊙ₗ n)).hom).mp
  erw [w.right, Category.assoc, i.hom.comm, ← Category.assoc, w.left,
    Category.assoc, hv m X n]
  rfl

/-- Detect positivity on the multiplication arrow of the categorical group. -/
theorem of_map (f : M ⊗ N ⟶ L) (e : μ (F) M N ≫ (F).map f = ofProduct T) :
    IsModuleProduct.{u,u+1} T := by
  obtain ⟨V,hv,rfl⟩ := toHom_surjective f
  exact hv.of_equivalent ((BrauerPicard.ofProduct_eq_iff T V).mp (e.symm.trans hv.map_toHom))

/-- A balanced square reflects positivity when its three arrows lift. -/
theorem of_square (hu : IsModuleProduct.{u,u+1} U)
    {a : BrauerPicard.Change M.positiveBimodule M'.positiveBimodule}
    {b : BrauerPicard.Change N.positiveBimodule N'.positiveBimodule}
    {c : BrauerPicard.Change L.positiveBimodule L'.positiveBimodule}
    (w : BrauerPicard.Square T U a b c)
    (ha : M.presentation.Lifts M'.presentation (BrauerPicard.ofEquivalence a))
    (hb : N.presentation.Lifts N'.presentation (BrauerPicard.ofEquivalence b))
    (hc : L.presentation.Lifts L'.presentation (BrauerPicard.ofEquivalence c)) :
    IsModuleProduct.{u,u+1} T := by
  obtain ⟨i,hi⟩ := ha.eq_map
  obtain ⟨j,hj⟩ := hb.eq_map
  obtain ⟨l,hl⟩ := hc.eq_map
  apply of_map ((i ⊗ₘ j) ≫ hu.toHom ≫ inv l)
  apply (cancel_mono ((F).map l)).mp
  rw [Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, Functor.map_comp, ← μ_natural_assoc, map_toHom, hi, hj, hl]
  exact ((BrauerPicard.square_iff T U a b c).mp ⟨w⟩).symm

end IsModuleProduct

variable {I : Type*} [Category* I]

/-- For fixed module labels a Picard diagram is determined by the underlying
Brauer–Picard diagram. -/
theorem eq_of_forgetDiagram_eq {x y : (pentagon k C).Diagram I}
    (ho : ∀ {i j : I} (f : i ⟶ j), x.obj f = y.obj f)
    (h : forgetDiagram x = forgetDiagram y) : x = y := by
  rcases x with ⟨⟨⟨ox,cx⟩,ax⟩,hx⟩
  rcases y with ⟨⟨⟨oy,cy⟩,ay⟩,hy⟩
  obtain rfl : @ox = @oy := by funext i j f; exact ho f
  have hd := congrArg Diagram.toDiagramData h
  have hc := congrArg DiagramData.toDiagramFrame hd
  have h₁ := (DiagramFrame.mk.inj hc).2
  obtain rfl : @cx = @cy := by
    funext i j l f g m p
    apply Subtype.ext
    exact congrArg (fun w => @w i j l f g m p)
      (eq_of_heq h₁)
  obtain rfl : @ax = @ay := eq_of_heq (DiagramData.mk.inj hd).2
  rfl

section Joined
variable {L : Type*} [Category* L] [DecidableEq L]
    {x : L → (pentagon k C).Diagram I} {y : (pentagon k C).Diagram I}
    (z : ∀ i, BrauerPicard.Comparison (forgetDiagram (x i)).toDiagramFrame (forgetDiagram y))
    (hz : ∀ i {a b : I} (f : a ⟶ b), ((x i).obj f).presentation.Lifts (y.obj f).presentation
      (BrauerPicard.ofEquivalence ((z i).J f)))

/-- Lift the entire interpolating diagram, including every mixed triangle,
to the prescribed positive actions on the edges. -/
def joined : (pentagon k C).Diagram (I × L) := by
  let t := BrauerPicard.Comparison.joined z
  let w : DiagramFrame (products k C) (I × L) := {
    obj := fun {a _} f => (x a.2).obj f.1
    comp := fun {a b _} {f g h} p =>
      ⟨_, IsModuleProduct.of_square (y.comp (congrArg (fun v => v.1) p)).property
        (t.change p) (hz a.2 f.1) (hz b.2 g.1) (hz a.2 h.1)⟩ }
  exact pullDiagram (x := w) t

theorem joined_comap (i : L) (h : (z i).pull = forgetDiagram (x i)) :
    (joined z hz).comap (Prod.sectL I i) = x i := by
  refine eq_of_forgetDiagram_eq (fun _ => rfl) ?_
  exact (BrauerPicard.Comparison.joined_pull z i).trans h

end Joined

/-- A comparison by bimodule changes lifting to module equivalences
gives a cylinder whose edge over the chosen object is isomorphic to the unit. -/
theorem related_of_comparison {x y : (pentagon k C).Diagram I} (i : I)
    (z : BrauerPicard.Comparison (forgetDiagram x).toDiagramFrame (forgetDiagram y))
    (h : z.pull = forgetDiagram x)
    (hz : ∀ {a b : I} (f : a ⟶ b), (x.obj f).presentation.Lifts (y.obj f).presentation
      (BrauerPicard.ofEquivalence (z.J f))) :
    Diagram.Related i x y := by
  let X : Fin 2 → (pentagon k C).Diagram I := Fin.cases x (fun _ => y)
  let Z : ∀ j, BrauerPicard.Comparison (forgetDiagram (X j)).toDiagramFrame (forgetDiagram y) :=
    Fin.cases z (fun _ => z.symm.trans z)
  have H : ∀ j {a b : I} (f : a ⟶ b), ((X j).obj f).presentation.Lifts (y.obj f).presentation
      (BrauerPicard.ofEquivalence ((Z j).J f)) := by
    intro j a b f
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact hz f
    · change (y.obj f).presentation.Lifts (y.obj f).presentation
        (BrauerPicard.ofEquivalence ((z.J f).symm.trans (z.J f)))
      rw [BrauerPicard.ofEquivalence_trans, BrauerPicard.ofEquivalence_symm]
      exact (hz f).symm.comp (hz f)
  exact ⟨joined Z H,joined_comap Z H 0 h,joined_comap Z H 1 z.symm_trans_pull,
    ⟨x.identityIso i⟩⟩

end CatLib.PicardModule
