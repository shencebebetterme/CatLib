/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:20:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Kernel
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Create
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Torsion

/-! # A cotensorable central coalgebra with nonassociative cotensor products

The equalizers of §6.1 in Bruguières–Lack–Virelizier (arXiv v4)
are preserved by K ⊗ −. Tensoring with ℤ/2 need not preserve them.
The two bracketings have different cardinalities for any choice
of equalizer objects carrying the specified coactions.
-/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Primitive
open CategoryTheory MonoidalCategory Category Limits BraidedCategory
open ModuleCat.MonoidalCategory LaxCentralCoalgebra
open scoped ComonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem embed_action :
    embed ≫ M.a ▷ N.A ≫ (α_ K M.A N.A).hom = insert N.A ≫ K ◁ embed := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  let y : K := (n,0)
  have zero : twice y = 0 := by rw [twice_apply]; exact Prod.ext (mul_zero _) rfl
  change (α_ K K N.A).hom ((g ⊗ₜ[ℤ] y + x ⊗ₜ[ℤ] twice y) ⊗ₜ[ℤ] (1 : ℤ)) = _
  rw [zero,TensorProduct.tmul_zero,add_zero]
  rfl

theorem trivial_kernel (p : structureMap.Product M N) : Trivial p.obj := by
  have flat : Module.Flat ℤ K := inferInstanceAs (Module.Flat ℤ (ℤ × ℤ))
  have : Mono (K ◁ p.incl) := inferInstanceAs (Mono ((tensorLeft K).map p.incl))
  have z : p.obj.a = insert p.obj.A := by
    change (show p.obj.A ⟶ K ⊗ p.obj.A from p.obj.a) = _
    rw [← cancel_mono (K ◁ p.incl),p.coaction,← cancel_epi (kernelIso p).inv]
    have h : (kernelIso p).inv ≫ p.incl = embed := p.fac _ _
    have t : (kernelIso p).inv ≫ insert p.obj.A = insert N.A ≫ K ◁ (kernelIso p).inv := rfl
    rw [← assoc,h,embed_action,← assoc,t,assoc,← whiskerLeft_comp,h]
  intro m
  rw [z]
  rfl

def leftIso (p : structureMap.Product M N) (q : structureMap.Product p.obj P) :
    q.obj.A ≅ P.A :=
  q.isoOfEq (pair_trivial (trivial_kernel p) (isTrivial _)) ≪≫
    whiskerRightIso (kernelIso p) P.A ≪≫ λ_ P.A

theorem sizes (p : structureMap.Product M N) (q : structureMap.Product p.obj P)
    (s : structureMap.Product N P) (t : structureMap.Product M s.obj) :
    Nat.card q.obj.A = 2 ∧ Nat.card t.obj.A = 4 := by
  rw [Nat.card_congr (leftIso p q).toLinearEquiv.toEquiv,
    Nat.card_congr (rightIso s t).toLinearEquiv.toEquiv,
    Nat.card_congr splitModTwo.toEquiv]
  change Nat.card (ZMod 2) = 2 ∧ _
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem no_associator (p : structureMap.Product M N) (q : structureMap.Product p.obj P)
    (s : structureMap.Product N P) (t : structureMap.Product M s.obj) :
    IsEmpty (q.obj.A ≅ t.obj.A) := by
  constructor
  intro i
  have h := Nat.card_congr i.toLinearEquiv.toEquiv
  rw [(sizes p q s t).1,(sizes p q s t).2] at h
  contradiction

/-- All the binary products exist, with the prescribed coaction. -/
def products (A B : Comodule K) : structureMap.Product A B := by
  have : Module.Flat ℤ K := inferInstanceAs (Module.Flat ℤ (ℤ × ℤ))
  exact structureMap.product commutative A B cotensorable

theorem concrete_sizes :
    Nat.card (products (products M N).obj P).obj.A = 2 ∧
    Nat.card (products M (products N P).obj).obj.A = 4 :=
  sizes (products M N) (products _ P) (products N P) (products M _)

/-- The hypotheses on page 33, with even an invertible half-braiding,
cannot imply the existence of a monoidal structure with those products. -/
theorem counterexample :
    structureMap.Cotensorable ∧ (∀ A, IsIso (structureMap.s A)) ∧
    Δ[K] ≫ structureMap.s K = Δ[K] ∧
    ∀ prod : ∀ A B, structureMap.Product A B,
      IsEmpty ((prod (prod M N).obj P).obj ≅ (prod M (prod N P).obj).obj) := by
  refine ⟨cotensorable,fun _ => inferInstance,commutative,fun prod => ⟨fun i => ?_⟩⟩
  exact (no_associator (prod M N) (prod _ P) (prod N P) (prod M _)).false
    ((Induced.tensorComonad K).forget.mapIso i)

end CatLib.Bimonad.Primitive
