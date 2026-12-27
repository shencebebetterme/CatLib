/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:50:28 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AdjunctionWeights
public import CatLib.CategoryTheory.Semisimple.LinearTransformations

/-! # Comparing multiplicity-free self-adjoint functors

Scale the simple summands so the two evaluations agree. Each condition
couples an oriented edge and its reverse. The edge ratios are the only
obstruction over an algebraically closed field.
-/

@[expose] public section
namespace CatLib.Semisimple.AdjunctionFrame
open CategoryTheory Category Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type*} [Field k] {t : k}
    {M N : Type*} [Category* M] [Abelian M] [Linear k M] [Category* N] [Abelian N] [Linear k N]
    {F : M ⥤ M} {G : N ⥤ N} {a : F ⊣ F} {b : G ⊣ G}
    {J : Type*} [Fintype J] {L : J → M} {m : J → J → ℕ}
    (E : M ⥤ N) [E.Additive] [E.Linear k]
    (A : AdjunctionFrame L m F a t) (B : AdjunctionFrame (E.obj ∘ L) m G b t)

theorem ext_u (i : J) {Y : M} {f g : F.obj (L i) ⟶ Y}
    (h : ∀ j, A.u i j ≫ f = A.u i j ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← A.total,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun j _ => by rw [assoc,assoc,h])

omit [Linear k N] [Functor.Linear k E] in
theorem ext_map (i : J) {Y : N} {f g : E.obj (F.obj (L i)) ⟶ Y}
    (h : ∀ j, E.map (A.u i j) ≫ f = E.map (A.u i j) ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← E.map_id,← A.total,E.map_sum,
    Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun j _ => by rw [E.map_comp,assoc,assoc,h])

variable (c : J → J → kˣ)

include A B c in
omit [Functor.Linear k E] in
theorem scale (i : J) :
    ∃ e : G.obj (E.obj (L i)) ≅ E.obj (F.obj (L i)),
      ∀ j, B.u i j ≫ e.hom = (c i j : k) • E.map (A.u i j) := by
  let f := ∑ j, (c i j : k) • (B.v i j ≫ E.map (A.u i j))
  let g := ∑ j, (c i j : k)⁻¹ • (E.map (A.v i j) ≫ B.u i j)
  have h (j : J) : B.u i j ≫ f = (c i j : k) • E.map (A.u i j) := by
    dsimp [f]
    rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Linear.comp_smul,← assoc]
      by_cases edge : m i j = 0
      · rw [((A.split i j).2 edge).1,E.map_zero,comp_zero]
      erw [(B.split i j).1 edge,id_comp]
    · intro l _ ne
      rw [Linear.comp_smul,← assoc,B.off i j l ne.symm,zero_comp,smul_zero]
  have q (j : J) : E.map (A.u i j) ≫ g = (c i j : k)⁻¹ • B.u i j := by
    dsimp [g]
    rw [Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Linear.comp_smul,← assoc,← E.map_comp]
      by_cases edge : m i j = 0
      · rw [((B.split i j).2 edge).1,comp_zero]
      rw [(A.split i j).1 edge,E.map_id,id_comp]
    · intro l _ ne
      rw [Linear.comp_smul,← assoc,← E.map_comp,A.off i j l ne.symm,E.map_zero,zero_comp,smul_zero]
  refine ⟨⟨f,g,?_,?_⟩,h⟩
  · apply B.ext_u i
    intro j
    erw [← assoc,h,Linear.smul_comp,q,smul_inv_smul₀ (Units.ne_zero _),comp_id]
  · apply A.ext_map E i
    intro j
    rw [← assoc,q,Linear.smul_comp,h,inv_smul_smul₀ (Units.ne_zero _),comp_id]

include A B in
omit [E.Additive] [Functor.Linear k E] in
theorem scales [IsAlgClosed k]
    (ratio : ∀ i j, m i j ≠ 0 → (A.z i j : k) / A.z j i = (B.z i j : k) / B.z j i) :
    ∃ c : J → J → kˣ, ∀ i j, m i j ≠ 0 →
      (c i j : k) * c j i * (A.z j i : k)⁻¹ = (B.z j i : k)⁻¹ := by
  let root (x : kˣ) : kˣ :=
    let h := IsAlgClosed.exists_pow_nat_eq (x : k) (by decide : 0 < (2 : ℕ))
    Units.mk0 h.choose (fun z => by
      have := h.choose_spec
      rw [z,zero_pow (by decide)] at this
      exact x.ne_zero this.symm)
  have sq (x : kˣ) : (root x : k) ^ 2 = x :=
    (IsAlgClosed.exists_pow_nat_eq (x : k) (by decide : 0 < (2 : ℕ))).choose_spec
  refine ⟨fun i j => root (A.z i j / B.z i j),fun i j h => ?_⟩
  have eq : A.z i j / B.z i j = A.z j i / B.z j i := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val]
    rw [div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _),mul_comm _ (B.z i j : k)]
    exact (div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)).mp (ratio i j h)
  dsimp only
  rw [eq,← pow_two,sq,Units.val_div_eq_div_val]
  field_simp

end CatLib.Semisimple.AdjunctionFrame

namespace CatLib.Semisimple
open CategoryTheory Category Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {k : Type*} [Field k] {t : k}
    {M N : Type*} [Category* M] [Abelian M] [Linear k M] [Category* N] [Abelian N] [Linear k N]

/-- Extend isomorphisms on simples between two linear functors. -/
theorem iso_from_simples (split : IsSplit k M) (ss : ∀ X : M, IsFiniteSemisimple X)
    (P Q : M ⥤ N) [P.Additive] [Q.Additive] [P.Linear k] [Q.Linear k]
    (e : ∀ i : SimpleClass M, P.obj i.rep ≅ Q.obj i.rep) :
    ∃ T : P ≅ Q, ∀ i : SimpleClass M, T.hom.app i.rep = (e i).hom := by
  let w := componentsLinearEquiv k split ss P Q
  let v := componentsLinearEquiv k split ss Q P
  let f := w.symm (fun i => (e i).hom)
  let g := v.symm (fun i => (e i).inv)
  have h (i : SimpleClass M) : f.app i.rep = (e i).hom := congrFun (w.apply_symm_apply _) i
  have q (i : SimpleClass M) : g.app i.rep = (e i).inv := congrFun (v.apply_symm_apply _) i
  refine ⟨⟨f,g,?_,?_⟩,h⟩
  · apply (componentsLinearEquiv k split ss P P).injective
    funext i
    change f.app i.rep ≫ g.app i.rep = 𝟙 _
    rw [h,q,Iso.hom_inv_id]
  · apply (componentsLinearEquiv k split ss Q Q).injective
    funext i
    change g.app i.rep ≫ f.app i.rep = 𝟙 _
    rw [h,q,Iso.inv_hom_id]

variable {F : M ⥤ M} {G : N ⥤ N} {a : F ⊣ F} {b : G ⊣ G}
    [F.Additive] [F.Linear k] [G.Additive] [G.Linear k]
    [Fintype (SimpleClass M)] {m : SimpleClass M → SimpleClass M → ℕ}
    (E : M ⥤ N) [E.Additive] [E.Linear k]
    (A : AdjunctionFrame (fun i : SimpleClass M => i.rep) m F a t)
    (B : AdjunctionFrame (fun i : SimpleClass M => E.obj i.rep) m G b t)

theorem AdjunctionFrame.intertwiner [IsAlgClosed k]
    (split : IsSplit k M) (ss : ∀ X : M, IsFiniteSemisimple X) (sym : ∀ i j, m i j = m j i)
    (ratio : ∀ i j, m i j ≠ 0 → (A.z i j : k) / A.z j i = (B.z i j : k) / B.z j i) :
    ∃ T : E ⋙ G ≅ F ⋙ E, ∀ x,
      G.map (T.hom.app x) ≫ T.hom.app (F.obj x) ≫ E.map (a.counit.app x) =
        b.counit.app (E.obj x) := by
  obtain ⟨c,hc⟩ := A.scales E B ratio
  choose e he using A.scale E B c
  obtain ⟨T,hT⟩ := iso_from_simples split ss (E ⋙ G) (F ⋙ E) e
  have edge (i j : SimpleClass M) : B.u i j ≫ T.hom.app i.rep = (c i j : k) • E.map (A.u i j) := by
    rw [hT]
    exact he _ _
  have cap (i : SimpleClass M) :
      G.map (T.hom.app i.rep) ≫ T.hom.app (F.obj i.rep) ≫ E.map (a.counit.app i.rep) =
        b.counit.app (E.obj i.rep) := by
    apply B.ext_map G i
    intro j
    rw [← assoc,← G.map_comp,edge,G.map_smul,Linear.smul_comp]
    have nat : G.map (E.map (A.u i j)) ≫ T.hom.app (F.obj i.rep) =
        T.hom.app j.rep ≫ E.map (F.map (A.u i j)) := T.hom.naturality _
    erw [← assoc,nat,assoc,← E.map_comp,A.cap,B.cap,E.map_smul,Linear.comp_smul]
    apply B.ext_u j
    intro l
    by_cases ne : l = i
    · subst l
      by_cases z : m j i = 0
      · rw [((B.split j i).2 z).1,zero_comp,zero_comp]
      erw [Linear.comp_smul,Linear.comp_smul,← assoc,edge,Linear.smul_comp,← E.map_comp,
        (A.split j i).1 z,E.map_id,Linear.comp_smul,(B.split j i).1 z,smul_smul,smul_smul]
      rw [mul_right_comm,hc i j (by rwa [sym])]
    · erw [Linear.comp_smul,Linear.comp_smul,← assoc,edge,Linear.smul_comp,← E.map_comp,
        A.off j l i ne,E.map_zero,smul_zero,smul_zero,smul_zero,Linear.comp_smul,
        B.off j l i ne,smul_zero]
  refine ⟨T,fun x => ?_⟩
  apply map_ext_simple (E ⋙ G ⋙ G) (ss x)
  intro i f
  dsimp only [Functor.comp_map]
  rw [← assoc,← G.map_comp]
  have nat : G.map (E.map f) ≫ T.hom.app x = T.hom.app i.rep ≫ E.map (F.map f) :=
    T.hom.naturality f
  have nat' : G.map (E.map (F.map f)) ≫ T.hom.app (F.obj x) =
      T.hom.app (F.obj i.rep) ≫ E.map (F.map (F.map f)) := T.hom.naturality _
  rw [nat,G.map_comp,assoc,← assoc (G.map (E.map (F.map f))),nat',assoc,← E.map_comp]
  erw [a.counit.naturality f,E.map_comp,← assoc,← assoc,assoc (G.map (T.hom.app i.rep)),cap]
  exact (b.counit.naturality (E.map f)).symm

end CatLib.Semisimple
