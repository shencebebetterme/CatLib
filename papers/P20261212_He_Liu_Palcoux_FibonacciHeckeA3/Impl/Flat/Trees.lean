/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Frame

/-! # Evaluating both ends of a vertical path -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Flat.Layout
open CategoryTheory MonoidalCategory CatLib.Connection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {A C : Type*} [Category* A] [FusionCategory ℂ A]
    [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Label → C} {X G : C ⥤ C} [X.Additive] {χ : G ⋙ X ≅ X ⋙ G}
    {U : A} {N : Network} {t : Label} {n : ℕ} [NeZero n]
    {slot : Fin (N.d t t) → Fin (N.d t t) → Fin n}
    (l : Layout N t slot) (s : Connection.Basis ℂ V)
    (h : Connection.Horizontal V X N.d) (r : Connection.Regular ℂ χ (V 0) U)

theorem root_cap {K : Cap ℂ N.d 0} (eq : K t l.a l.b = 1) :
    h.cap s (r.ev ((l.frame s h r).cap 1)) 0 = K := by
  funext j i k
  have he := l.only j i.pos
  subst j
  rw [l.src i,l.ret k,eq,Connection.Horizontal.cap,r.evRoot (l.start h)]
  change h.coeff s 0 0 (X.map (h.out 0 t l.a) ≫ r.cap (l.start h) (l.cap s h r 1)) _ _ _ = _
  rw [l.eval_cap]
  change h.pairs s 0 0 (h.joinOut h 0 0 ⟨t,l.a,l.b⟩) ⟨t,l.a,l.b⟩ = _
  rw [h.pairs_out,ite_eq_left rfl]

theorem root_tri (f : U ⊗ U ⟶ U) {T : Tri ℂ N.d 0}
    (eq : ∀ j, T t t l.a l.a j = (l.frame s h r).v.equivFun f j) :
    h.tri s (r.mul f) 0 = T := by
  funext y j a b c
  have hy := l.only y a.pos
  have hj := l.only j b.pos
  subst y j
  rw [l.src a,l.src b,eq]
  change h.coeff s 0 t ((r.mul f).app (V 0) ≫ (l.start h).hom) t l.a c =
    (Module.Basis.ofEquivFun (l.two s h r)).equivFun f c
  rw [r.atRoot,Module.Basis.equivFun_ofEquivFun]
  change (s.scale t).symm ((h.into t t c ≫ X.map (h.into 0 t l.a)) ≫
      X.map (h.out 0 t l.a) ≫ r.two (l.start h) f) = _
  rw [Category.assoc,← Category.assoc (X.map _),← X.map_comp,h.dual,ite_eq_left rfl,
    X.map_id,Category.id_comp]
  rfl

theorem root_vector (u : Fin (N.d t t) → ℂ) {T : Tri ℂ N.d 0}
    (eq : ∀ j, T t t l.a l.a j = u j) :
    h.tri s (r.mul ((l.frame s h r).tri u)) 0 = T := by
  apply l.root_tri
  intro j
  rw [PathFrame.tri,LinearEquiv.apply_symm_apply,eq]

theorem root_basis (i : Fin (N.d t t)) {T : Tri ℂ N.d 0}
    (eq : ∀ j, T t t l.a l.a j = if i = j then 1 else 0) :
    h.tri s (r.mul ((l.frame s h r).v i)) 0 = T := by
  apply l.root_tri
  intro j
  rw [Module.Basis.equivFun_self,eq]

theorem right_cap (j : Fin n) :
    (l.frame s h r).out ((α_ U U U).hom ≫ U ◁ (l.frame s h r).cap 1 ≫ (ρ_ U).hom) j =
    h.cap s (r.ev ((l.frame s h r).cap 1)) t (l.paths j).1 (l.paths j).2.1 (l.paths j).2.2 := by
  rw [PathFrame.out,frame,Module.Basis.equivFun_ofEquivFun]
  simp only [out,LinearEquiv.trans_apply,r.rightCap]
  rfl

theorem right_scalar (f : U ⊗ U ⟶ U) (j : Fin (N.d t t)) :
    (l.frame s h r).toUnit ((α_ U U U).hom ≫ U ◁ f ≫ (l.frame s h r).cap 1) j =
    h.tri s (r.mul f) t 0 t l.b j l.b := by
  rw [PathFrame.toUnit,frame,Module.Basis.equivFun_ofEquivFun]
  simp only [unit,LinearEquiv.trans_apply,Regular.unit,r.right]
  change order l.scalar (h.pairs s t 0 ((r.mul f).app _ ≫ r.cap (l.start h) (l.cap s h r 1))) j = _
  rw [l.eval_cap]
  rfl

theorem right_entry (f : U ⊗ U ⟶ U) (i : Fin (N.d t t)) (j : Fin n) :
    (l.frame s h r).out ((α_ U U U).hom ≫ U ◁ f ≫ (l.frame s h r).v i) j =
    h.tri s (r.mul f) t t (l.paths j).1 i (l.paths j).2.1 (l.paths j).2.2 := by
  rw [PathFrame.out,frame,Module.Basis.equivFun_ofEquivFun]
  simp only [out,LinearEquiv.trans_apply,Regular.three,r.right]
  change order l.paths (h.pairs s t t ((r.mul f).app _ ≫
    r.two (l.start h) (Module.Basis.ofEquivFun (l.two s h r) i))) j = _
  rw [l.eval_v]
  rfl

theorem right_pair (f : U ⊗ U ⟶ U) (u : Fin (N.d t t) → ℂ) (j : Fin n) :
    (l.frame s h r).out ((α_ U U U).hom ≫ U ◁ f ≫ (l.frame s h r).tri u) j =
    ∑ i, u i * h.tri s (r.mul f) t t (l.paths j).1 i (l.paths j).2.1 (l.paths j).2.2 := by
  simp only [PathFrame.tri, Module.Basis.equivFun_symm_apply, Preadditive.comp_sum,
    Linear.comp_smul,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,l.right_entry]

end CatLib.MoritaClassification.Flat.Layout
