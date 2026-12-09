module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.TypeStar

/-!
# Disjoint Compositum Automorphism Extension (`CompositumExtension`)

Proves `extendAlgEquiv_of_disjoint`: any `A`-algebra automorphism of `K₁` extends uniquely
to `K₁ ⊔ E'` fixing `E'` pointwise whenever `E' / A` is finite Galois and `K₁ ⊓ E' = ⊥`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section CompositumExtension

/-- Any `A`-algebra automorphism of `K₁` extends uniquely to `K₁ ⊔ E'` fixing `E'` pointwise
when `E' / A` is finite Galois and `K₁ ⊓ E' = ⊥`. -/
theorem extendAlgEquiv_of_disjoint {A B : Type*} [Field A] [Field B] [Algebra A B]
    (K₁ E' : IntermediateField A B) [FiniteDimensional A E'] [IsGalois A E']
    (hdisj : K₁ ⊓ E' = ⊥) (ψ : K₁ ≃ₐ[A] K₁) :
    ∃ ψ_ext : ↥(K₁ ⊔ E') ≃ₐ[A] ↥(K₁ ⊔ E'),
      (∀ x : K₁, ψ_ext ⟨x.1, (le_sup_left : K₁ ≤ K₁ ⊔ E') x.2⟩ =
        ⟨(ψ x).1, (le_sup_left : K₁ ≤ K₁ ⊔ E') (ψ x).2⟩) ∧
      (∀ e : E', ψ_ext ⟨e.1, (le_sup_right : E' ≤ K₁ ⊔ E') e.2⟩ =
        ⟨e.1, (le_sup_right : E' ≤ K₁ ⊔ E') e.2⟩) := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element A E'
  let θ : B := θ₀.1
  have hθ_int_E' : IsIntegral A θ₀ := Algebra.IsIntegral.isIntegral θ₀
  have hθ_int_A : IsIntegral A θ := hθ_int_E'.map E'.val
  have hθ_int_K₁ : IsIntegral K₁ θ := hθ_int_A.tower_top
  let f : Polynomial K₁ := minpoly K₁ θ
  let g : Polynomial A := minpoly A θ
  have hf_dvd_g : f ∣ g.map (algebraMap A K₁) :=
    minpoly.dvd K₁ θ (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have hg_eq_θ₀ : g = minpoly A θ₀ := minpoly.algHom_eq E'.val Subtype.val_injective θ₀
  have hg_splits_E' : (g.map (algebraMap A E')).Splits := by
    rw [hg_eq_θ₀]; exact Normal.splits inferInstance θ₀
  have hg_splits_B : (g.map (algebraMap A B)).Splits := by
    rw [show g.map (algebraMap A B) = (g.map (algebraMap A E')).map (algebraMap E' B) from by
      rw [Polynomial.map_map]; rfl]
    exact hg_splits_E'.map (algebraMap E' B)
  have hdvd_B : f.map (algebraMap K₁ B) ∣ g.map (algebraMap A B) := by
    rw [show algebraMap A B = (algebraMap K₁ B).comp (algebraMap A K₁) from
      IsScalarTower.algebraMap_eq A K₁ B, ← Polynomial.map_map]
    exact Polynomial.map_dvd (algebraMap K₁ B) hf_dvd_g
  have hf_splits_B : (f.map (algebraMap K₁ B)).Splits :=
    hg_splits_B.of_dvd (Polynomial.map_ne_zero (minpoly.ne_zero hθ_int_A)) hdvd_B
  have hroot_mem_E' : ∀ r ∈ (f.map (algebraMap K₁ B)).roots, r ∈ E' := by
    intro r hr
    have hr_g : r ∈ (g.map (algebraMap A B)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hθ_int_A)),
        Polynomial.IsRoot.def]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_B
        ((Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hθ_int_K₁))).mp hr)
    have hprod := hg_splits_E'.eq_prod_roots
    have hl : (g.map (algebraMap A E')).leadingCoeff = 1 :=
      ((minpoly.monic hθ_int_A).map _).leadingCoeff
    rw [hl, Polynomial.C_1, one_mul] at hprod
    have hprod_B : g.map (algebraMap A B) =
        (Multiset.map (fun b : B ↦ Polynomial.X - Polynomial.C b)
          (Multiset.map (fun x : E' ↦ (x : B)) (g.map (algebraMap A E')).roots)).prod := by
      rw [show g.map (algebraMap A B) = (g.map (algebraMap A E')).map (algebraMap E' B) from by
        rw [Polynomial.map_map]; rfl]
      rw [hprod, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1; ext x; simp
    rw [hprod_B, Polynomial.roots_multiset_prod_X_sub_C] at hr_g
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hr_g
    exact x.2
  have hf_coeff_mem : ∀ i : ℕ, (f.coeff i : B) ∈ E' := by
    intro i
    have hfp := hf_splits_B.eq_prod_roots
    have hl : (f.map (algebraMap K₁ B)).leadingCoeff = 1 :=
      ((minpoly.monic hθ_int_K₁).map _).leadingCoeff
    rw [hl, Polynomial.C_1, one_mul] at hfp
    have hmem_poly : ∀ L : Multiset B, (∀ r ∈ L, r ∈ E') →
        ∃ P : Polynomial E', P.map (algebraMap E' B) =
          (Multiset.map (fun r ↦ Polynomial.X - Polynomial.C r) L).prod := by
      intro L hL
      induction L using Multiset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | cons a s ih =>
        obtain ⟨Ps, hPs⟩ := ih fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
        refine ⟨(Polynomial.X - Polynomial.C ⟨a, hL a (Multiset.mem_cons_self a s)⟩) * Ps, ?_⟩
        rw [Polynomial.map_mul, Multiset.map_cons, Multiset.prod_cons, hPs, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C]
        rfl
    obtain ⟨PE, hPE⟩ := hmem_poly _ hroot_mem_E'
    rw [← hfp] at hPE
    have hci := congrArg (fun p : Polynomial B ↦ p.coeff i) hPE
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hci
    change ((PE.coeff i : E') : B) = (f.coeff i : B) at hci
    rw [← hci]
    exact (PE.coeff i).2
  have hf_coeff_A : ∀ i : ℕ, ∃ a : A, algebraMap A K₁ a = f.coeff i := fun i ↦ by
    have hm : (f.coeff i : B) ∈ K₁ ⊓ E' := ⟨(f.coeff i).2, hf_coeff_mem i⟩
    rw [hdisj, IntermediateField.mem_bot] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, Subtype.ext ha⟩
  let f₀ : Polynomial A := ∑ i ∈ f.support, Polynomial.monomial i (hf_coeff_A i).choose
  have hf₀_map : f₀.map (algebraMap A K₁) = f := by
    dsimp only [f₀]
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_support f]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_monomial, (hf_coeff_A i).choose_spec]
  have hf_eq : f = g.map (algebraMap A K₁) := by
    have hgf₀ : g ∣ f₀ := by
      refine minpoly.dvd A θ ?_
      have h1 : Polynomial.aeval θ (f₀.map (algebraMap A K₁)) = 0 := by
        rw [hf₀_map]; exact minpoly.aeval K₁ θ
      rwa [Polynomial.aeval_map_algebraMap] at h1
    have hgdvd : g.map (algebraMap A K₁) ∣ f := by
      rw [← hf₀_map]; exact Polynomial.map_dvd (algebraMap A K₁) hgf₀
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hθ_int_K₁)
      ((minpoly.monic hθ_int_A).map _) (associated_of_dvd_dvd hf_dvd_g hgdvd)
  let K_ext := K₁ ⊔ E'
  let θ_ext : ↥K_ext := ⟨θ, (le_sup_right : E' ≤ K₁ ⊔ E') θ₀.2⟩
  let : Algebra K₁ ↥K_ext := (IntermediateField.inclusion (le_sup_left : K₁ ≤ K_ext)).toAlgebra
  have : IsScalarTower A K₁ ↥K_ext :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : IsScalarTower K₁ ↥K_ext B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hθ_ext_int : IsIntegral K₁ θ_ext := by
    refine ⟨f, minpoly.monic hθ_int_K₁, Subtype.ext ?_⟩
    have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K₁ ↥K_ext B) θ_ext f
    change Polynomial.aeval θ f = algebraMap ↥K_ext B (Polynomial.aeval θ_ext f) at h1
    rw [minpoly.aeval] at h1
    exact h1.symm
  have h_top : IntermediateField.adjoin K₁ {θ_ext} = ⊤ := by
    let K_θ := IntermediateField.adjoin K₁ {θ_ext}
    let S_E' : IntermediateField A E' :=
      { carrier := {e : E' | (⟨e.1, (le_sup_right : E' ≤ K₁ ⊔ E') e.2⟩ : ↥K_ext) ∈ K_θ}
        mul_mem' := fun {u v} hu hv ↦ K_θ.mul_mem hu hv
        one_mem' := K_θ.one_mem
        add_mem' := fun {u v} hu hv ↦ K_θ.add_mem hu hv
        zero_mem' := K_θ.zero_mem
        algebraMap_mem' := fun a ↦ (K_θ.restrictScalars A).algebraMap_mem a
        inv_mem' := fun {u} hu ↦ K_θ.inv_mem hu }
    have hθ_in_SE' : IntermediateField.adjoin A {θ₀} ≤ S_E' :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K₁ θ_ext)
    let S_B : IntermediateField A B := (K_θ.restrictScalars A).map K_ext.val
    have hK₁_le : K₁ ≤ S_B := fun k hk ↦
      ⟨⟨k, (le_sup_left : K₁ ≤ K₁ ⊔ E') hk⟩, K_θ.algebraMap_mem ⟨k, hk⟩, rfl⟩
    have hE'_le : E' ≤ S_B := fun e he ↦
      ⟨⟨e, (le_sup_right : E' ≤ K₁ ⊔ E') he⟩,
        hθ_in_SE' (hθ₀.symm ▸ IntermediateField.mem_top :
          (⟨e, he⟩ : E') ∈ IntermediateField.adjoin A {θ₀}), rfl⟩
    have hKext_le : K_ext ≤ S_B := sup_le hK₁_le hE'_le
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨⟨y, hyK⟩, hy, hyx⟩ := hKext_le hx
    change y = x at hyx
    subst hyx
    exact hy
  let pb_sub := IntermediateField.adjoin.powerBasis hθ_ext_int
  let pb : PowerBasis K₁ ↥K_ext :=
    pb_sub.map ((IntermediateField.equivOfEq h_top).trans IntermediateField.topEquiv)
  have hpb_gen : pb.gen = θ_ext := by
    simp [pb, pb_sub, IntermediateField.adjoin.powerBasis_gen]
  have hmin_ext : minpoly K₁ θ_ext = f :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom K₁ ↥K_ext B) Subtype.val_injective θ_ext).symm
  let e_adj : AdjoinRoot f ≃ₐ[K₁] ↥K_ext :=
    AdjoinRoot.equiv' f pb
      (by rw [hpb_gen, hmin_ext]; exact AdjoinRoot.eval₂_root f)
      (by rw [hpb_gen, ← hmin_ext]; exact minpoly.aeval K₁ θ_ext)
  have hf_map_ψ (φ : K₁ ≃ₐ[A] K₁) : f.map φ.toRingHom = f := by
    rw [hf_eq, Polynomial.map_map]; congr 1; exact RingHom.ext fun a ↦ φ.commutes a
  let liftHom (φ : K₁ ≃ₐ[A] K₁) : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift ((AdjoinRoot.of f).comp φ.toRingHom) (AdjoinRoot.root f) <| by
      change Polynomial.eval₂ ((AdjoinRoot.of f).comp φ.toRingHom) (AdjoinRoot.root f) f = 0
      rw [← Polynomial.eval₂_map, hf_map_ψ φ]
      exact AdjoinRoot.eval₂_root f
  have h_eval_mk (q : Polynomial K₁) :
      Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) q = AdjoinRoot.mk f q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, hp, hq, map_add]
    | monomial n a => rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  let σ_adj : AdjoinRoot f ≃+* AdjoinRoot f :=
    { toFun := liftHom ψ
      invFun := liftHom ψ.symm
      left_inv := fun z ↦ by
        induction z using AdjoinRoot.induction_on with
        | ih p =>
          simp only [liftHom, AdjoinRoot.lift_mk]
          have h1 : Polynomial.eval₂ ((AdjoinRoot.of f).comp ψ.toRingHom) (AdjoinRoot.root f) p =
              AdjoinRoot.mk f (p.map ψ.toRingHom) := by
            rw [← Polynomial.eval₂_map]; exact h_eval_mk _
          rw [h1, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, Polynomial.map_map]
          have hid : ψ.symm.toRingHom.comp ψ.toRingHom = RingHom.id K₁ :=
            RingHom.ext fun k ↦ ψ.symm_apply_apply k
          rw [hid, Polynomial.map_id]; exact h_eval_mk p
      right_inv := fun z ↦ by
        induction z using AdjoinRoot.induction_on with
        | ih p =>
          simp only [liftHom, AdjoinRoot.lift_mk]
          have h1 : Polynomial.eval₂ ((AdjoinRoot.of f).comp ψ.symm.toRingHom) (AdjoinRoot.root f) p =
              AdjoinRoot.mk f (p.map ψ.symm.toRingHom) := by
            rw [← Polynomial.eval₂_map]; exact h_eval_mk _
          rw [h1, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, Polynomial.map_map]
          have hid : ψ.toRingHom.comp ψ.symm.toRingHom = RingHom.id K₁ :=
            RingHom.ext fun k ↦ ψ.apply_symm_apply k
          rw [hid, Polynomial.map_id]; exact h_eval_mk p
      map_mul' := (liftHom ψ).map_mul
      map_add' := (liftHom ψ).map_add }
  let σ_ext_ring : ↥K_ext ≃+* ↥K_ext :=
    (e_adj.symm.toRingEquiv.trans σ_adj).trans e_adj.toRingEquiv
  let ψ_ext : ↥K_ext ≃ₐ[A] ↥K_ext :=
    { toRingEquiv := σ_ext_ring
      commutes' := fun a ↦ by
        change e_adj (σ_adj (e_adj.symm (algebraMap A ↥K_ext a))) = _
        have haK : algebraMap A ↥K_ext a = algebraMap K₁ ↥K_ext (algebraMap A K₁ a) :=
          IsScalarTower.algebraMap_apply A K₁ ↥K_ext a
        rw [haK, AlgEquiv.commutes e_adj.symm]
        change e_adj (liftHom ψ (AdjoinRoot.of f (algebraMap A K₁ a))) = _
        rw [AdjoinRoot.lift_of, RingHom.comp_apply]
        change e_adj (algebraMap K₁ (AdjoinRoot f) (ψ (algebraMap A K₁ a))) = _
        rw [ψ.commutes a, e_adj.commutes] }
  refine ⟨ψ_ext, fun x ↦ ?_, fun e ↦ ?_⟩
  · change e_adj (σ_adj (e_adj.symm ⟨x.1, (le_sup_left : K₁ ≤ K₁ ⊔ E') x.2⟩)) = _
    have hxK : (⟨x.1, (le_sup_left : K₁ ≤ K₁ ⊔ E') x.2⟩ : ↥K_ext) = algebraMap K₁ ↥K_ext x := rfl
    rw [hxK, AlgEquiv.commutes e_adj.symm]
    change e_adj (liftHom ψ (AdjoinRoot.of f x)) = _
    rw [AdjoinRoot.lift_of, RingHom.comp_apply]
    change e_adj (algebraMap K₁ (AdjoinRoot f) (ψ x)) = _
    exact e_adj.commutes (ψ x)
  · have he0 : e ∈ IntermediateField.adjoin A {θ₀} := hθ₀.symm ▸ IntermediateField.mem_top
    let S_fix : IntermediateField A E' :=
      { carrier := {e : E' | ψ_ext ⟨e.1, (le_sup_right : E' ≤ K₁ ⊔ E') e.2⟩ =
          ⟨e.1, (le_sup_right : E' ≤ K₁ ⊔ E') e.2⟩}
        mul_mem' := fun {u v} hu hv ↦ by
          change ψ_ext (⟨u.1, (le_sup_right : E' ≤ K₁ ⊔ E') u.2⟩ *
            ⟨v.1, (le_sup_right : E' ≤ K₁ ⊔ E') v.2⟩) = _
          rw [map_mul, hu, hv]; rfl
        one_mem' := by exact map_one ψ_ext
        add_mem' := fun {u v} hu hv ↦ by
          change ψ_ext (⟨u.1, (le_sup_right : E' ≤ K₁ ⊔ E') u.2⟩ +
            ⟨v.1, (le_sup_right : E' ≤ K₁ ⊔ E') v.2⟩) = _
          rw [map_add, hu, hv]; rfl
        zero_mem' := by exact map_zero ψ_ext
        algebraMap_mem' := fun a ↦ by exact ψ_ext.commutes a
        inv_mem' := fun {u} hu ↦ by
          change ψ_ext (⟨u.1, (le_sup_right : E' ≤ K₁ ⊔ E') u.2⟩⁻¹) = _
          rw [map_inv₀, hu]; rfl }
    have hθ_fix : θ₀ ∈ S_fix := by
      change ψ_ext θ_ext = θ_ext
      change e_adj (σ_adj (e_adj.symm θ_ext)) = θ_ext
      have hroot : e_adj (AdjoinRoot.root f) = θ_ext := by
        dsimp only [e_adj]
        rw [AdjoinRoot.equiv'_apply]
        change (AdjoinRoot.lift (Algebra.ofId K₁ ↥K_ext).toRingHom pb.gen
          (by change Polynomial.aeval pb.gen f = 0; rw [hpb_gen, ← hmin_ext]; exact minpoly.aeval _ _))
          (AdjoinRoot.root f) = θ_ext
        rw [AdjoinRoot.lift_root]
        exact hpb_gen
      have hegen : e_adj.symm θ_ext = AdjoinRoot.root f := e_adj.symm_apply_eq.mpr hroot.symm
      rw [hegen]
      change e_adj (liftHom ψ (AdjoinRoot.root f)) = _
      rw [AdjoinRoot.lift_root]
      exact hroot
    have hle : IntermediateField.adjoin A {θ₀} ≤ S_fix :=
      IntermediateField.adjoin_simple_le_iff.mpr hθ_fix
    exact hle he0

end CompositumExtension

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
