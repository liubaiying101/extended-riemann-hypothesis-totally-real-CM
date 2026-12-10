module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Adelic open-level and restricted-product subgroup helpers

Topology and containment lemmas for restricted-product level subgroups of `D.QuatAdelic`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section AdelicLevels

variable {F : Type} [Field F] [NumberField F]

private lemma evalAt_singleQuatUnit_self (D : QuatAlg F) (v : New.FinPlace F)
    (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v)
    (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

private lemma eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y := Units.ext <| QuaternionAlgebra.ext
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
  (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w)) (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

private lemma continuous_quatCoord (D : QuatAlg F) :
    Continuous (fun y : D.AdelicRing ↦ y.re) ∧ Continuous (fun y : D.AdelicRing ↦ y.imI) ∧
    Continuous (fun y : D.AdelicRing ↦ y.imJ) ∧ Continuous (fun y : D.AdelicRing ↦ y.imK) :=
  let h0 : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) := continuous_induced_dom
  ⟨(continuous_apply 0).comp h0, (continuous_apply 1).comp h0, (continuous_apply 2).comp h0, (continuous_apply 3).comp h0⟩

private lemma isOpen_and_isCompact_quatIntegral (D : QuatAlg F) :
    IsOpen {z : D.AdelicRing | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F} ∧
    IsCompact {z : D.AdelicRing | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F} := by
  let e := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let O4 : Set (Fin 4 → New.𝔸f F) := Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F))
  have hpre : {z : D.AdelicRing | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F} = e ⁻¹' O4 := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, O4, e, QuaternionAlgebra.equivTuple_apply]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩
  have him : {z : D.AdelicRing | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F} = e.symm '' O4 := by
    ext z; rw [hpre]; exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩, fun ⟨w, hw, hwe⟩ ↦ by subst hwe; simpa using hw⟩
  exact ⟨hpre ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).preimage continuous_induced_dom,
    him ▸ (isCompact_univ_pi fun _ ↦ New.isCompact_Ô).image (continuous_induced_rng.mpr (by
      change Continuous fun x : Fin 4 → New.𝔸f F ↦ e (e.symm x); simp only [Equiv.apply_symm_apply]; exact continuous_id))⟩

private lemma isOpen_subgroup_of_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (H : Subgroup G) (hH : (H : Set G) ∈ nhds (1 : G)) : IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]; intro h hh
  exact Filter.mem_of_superset ((continuous_const.mul continuous_id :
    Continuous fun x : G ↦ h⁻¹ * x).continuousAt.preimage_mem_nhds (by simpa using hH)) fun x hx ↦ by simpa [mul_assoc] using H.mul_mem hh hx

private lemma exists_nat_mul_basis_mem_order (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : F) • (1 : D.Carrier) ∈ 𝒪.carrier ∧ (N : F) • (quatUnitI : D.Carrier) ∈ 𝒪.carrier ∧
      (N : F) • (quatUnitJ : D.Carrier) ∈ 𝒪.carrier ∧ (N : F) • (quatUnitK : D.Carrier) ∈ 𝒪.carrier := by
  have hmem (b : D.Carrier) : ∃ s : Finset D.Carrier, (∀ y ∈ s, y ∈ 𝒪.carrier) ∧ ∃ c : D.Carrier → F, ∑ y ∈ s, c y • y = b := by
    obtain ⟨s, hs_sub, hs_span⟩ := Submodule.mem_span_finite_of_mem_span (𝒪.span_eq_top ▸ Submodule.mem_top : b ∈ Submodule.span F (𝒪.carrier : Set D.Carrier))
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hs_span; exact ⟨s, hs_sub, c, hc⟩
  let basis : Fin 4 → D.Carrier := ![1, quatUnitI, quatUnitJ, quatUnitK]; choose s hs_sub c hc using fun i ↦ hmem (basis i)
  obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô (fun p : (Σ i : Fin 4, s i) ↦ algebraMap F (New.𝔸f F) (c p.1 p.2))
  have hmul_mem (i : Fin 4) : (N : F) • basis i ∈ 𝒪.carrier := by
    rw [← hc i, Finset.smul_sum]; refine 𝒪.carrier.sum_mem fun y hy ↦ ?_
    let r : 𝓞 F := ⟨(N : F) * c i y, New.algebraMap_mem_Ô.mp (by rw [map_mul, map_natCast]; exact hN_mem ⟨i, ⟨y, hy⟩⟩)⟩
    rw [smul_smul, show ((N : F) * c i y) • y = algebraMap F D.Carrier (r : F) * y from by rw [← Algebra.smul_def]; rfl]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem r) (hs_sub i y hy)
  exact ⟨N, hN, hmul_mem 0, hmul_mem 1, hmul_mem 2, hmul_mem 3⟩

private lemma continuous_evalAt_loc (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) :
    Continuous (fun g : D.QuatAdelic ↦ Units.map φ_u.toMonoidHom (D.evalAt u g)) := by
  let f : D.AdelicRing →* Matrix (Fin 2) (Fin 2) (New.LocField u) := φ_u.toMonoidHom.comp (quatMap (New.evalAt u)).toMonoidHom
  change Continuous (Units.map f); refine Continuous.units_map _ ?_; have hc := continuous_quatCoord D
  rw [show (f : D.AdelicRing → Matrix (Fin 2) (Fin 2) (New.LocField u)) = fun y ↦ New.evalAt u y.re • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) +
      New.evalAt u y.imI • φ_u quatUnitI + New.evalAt u y.imJ • φ_u quatUnitJ + New.evalAt u y.imK • φ_u quatUnitK from by
    ext1 y; let q : D.atFinPlace u := quatMap (New.evalAt u) y; change φ_u q = _; rw [quat_decomp q]; simp only [map_add, map_smul, map_one]; rfl]
  exact ((((New.continuous_evalAt u).comp hc.1).smul continuous_const).add (((New.continuous_evalAt u).comp hc.2.1).smul continuous_const)).add
    (((New.continuous_evalAt u).comp hc.2.2.1).smul continuous_const) |>.add (((New.continuous_evalAt u).comp hc.2.2.2).smul continuous_const)

private lemma continuous_quatLocEmb (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) :
    Continuous ((D.singleQuatUnit u).comp (Units.map φ_u.symm.toMonoidHom)) := by
  let toAd (x : D.atFinPlace u) : D.AdelicRing := ⟨1 + New.singleAdele u (x.re - 1), New.singleAdele u x.imI, New.singleAdele u x.imJ, New.singleAdele u x.imK⟩
  have hcc (p : D.atFinPlace u → New.LocField u) (hp : ∀ x y, p (x + y) = p x + p y) (hps : ∀ (s : New.LocField u) x, p (s • x) = s * p x) :
      Continuous (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ p (φ_u.symm M)) := by
    rw [show (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ p (φ_u.symm M)) = fun M ↦ ∑ r : Fin 2, ∑ c : Fin 2, M r c * p (φ_u.symm (matUnit (New.LocField u) r c)) from by
      ext1 M; conv_lhs => rw [mat_decomp M]
      simp only [Fin.sum_univ_two, map_add, map_smul, hp, hps]]
    fun_prop
  have htoAd : Continuous (fun M : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ toAd (φ_u.symm M)) := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro i
    fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, toAd]
    exacts [continuous_const.add ((New.continuous_singleAdele u).comp ((hcc QuaternionAlgebra.re (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).sub continuous_const)),
      (New.continuous_singleAdele u).comp (hcc QuaternionAlgebra.imI (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)),
      (New.continuous_singleAdele u).comp (hcc QuaternionAlgebra.imJ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)),
      (New.continuous_singleAdele u).comp (hcc QuaternionAlgebra.imK (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))]
  rw [Units.continuous_iff]; refine ⟨htoAd.comp Units.continuous_val, ?_⟩
  change Continuous fun g : GL (Fin 2) (New.LocField u) ↦ (((D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))⁻¹ : D.QuatAdelic) : D.AdelicRing)
  rw [show (fun g : GL (Fin 2) (New.LocField u) ↦ (((D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))⁻¹ : D.QuatAdelic) : D.AdelicRing)) =
      fun g ↦ toAd (φ_u.symm (g⁻¹).val) from by ext1 g; rw [← map_inv, ← map_inv]; rfl]
  exact htoAd.comp Units.continuous_coe_inv

private lemma units_nhds_one_mem {α : Type*} [Monoid α] [TopologicalSpace α] {U : Set αˣ} (hU : U ∈ nhds (1 : αˣ)) :
    ∃ W ∈ nhds (1 : α), ∀ u : αˣ, u.val ∈ W → (u⁻¹).val ∈ W → u ∈ U := by
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, Filter.mem_comap] at hU; obtain ⟨V, hV, hV_sub⟩ := hU
  simp only [Units.embedProduct_apply, inv_one, Units.val_one, MulOpposite.op_one, nhds_prod_eq, Filter.mem_prod_iff] at hV; obtain ⟨W₁, hW₁, W₂', hW₂', hprod⟩ := hV
  exact ⟨W₁ ∩ MulOpposite.op ⁻¹' W₂', Filter.inter_mem hW₁ (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds (by simpa using hW₂')), fun u h1 h2 ↦ hV_sub (hprod ⟨h1.1, h2.2⟩)⟩

private lemma exists_mem_nhds_val_le_exp {u : New.FinPlace F} {W : Set (New.LocField u)} (hW : W ∈ nhds (1 : New.LocField u)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(m : ℤ)) → z ∈ W := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ((continuous_id.add continuous_const : Continuous fun x : New.LocField u ↦ x + 1).continuousAt.preimage_mem_nhds (by simpa using hW))
  let δ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val; have hδ : δ ≠ 0 := (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (Units.zero_lt γ)).ne'
  let k : ℤ := WithZero.log δ; let m : ℕ := Int.natAbs (-k) + 1; refine ⟨m, Nat.succ_pos _, fun z hz ↦ ?_⟩
  have hlt : WithZero.exp (-(m : ℤ)) < δ := by rw [← WithZero.exp_log hδ, WithZero.exp_lt_exp]; change -(m : ℤ) < k; omega
  simpa [sub_add_cancel] using hγ ((Valuation.restrict_lt_iff_lt_embedding Valued.v).mpr (hz.trans_lt hlt))

private lemma det_sub_one_val_le {u : New.FinPlace F} {r : ℕ} (hr : 0 < r) {M : Matrix (Fin 2) (Fin 2) (New.LocField u)}
    (hM : ∀ i j : Fin 2, Valued.v (M i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ WithZero.exp (-(r : ℤ))) :
    Valued.v (M.det - 1) ≤ WithZero.exp (-(r : ℤ)) := by
  have hlt1 : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have h00 : Valued.v (M 0 0 - 1) ≤ WithZero.exp (-(r : ℤ)) := by simpa using hM 0 0
  have h11 : Valued.v (M 1 1 - 1) ≤ WithZero.exp (-(r : ℤ)) := by simpa using hM 1 1
  rw [show M.det - 1 = (M 0 0 - 1) * (M 1 1 - 1) + (M 0 0 - 1) + (M 1 1 - 1) - M 0 1 * M 1 0 by rw [Matrix.det_fin_two]; ring]
  exact (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ((Valuation.map_mul _ _ _).trans_le ((mul_le_of_le_one_left' (h00.trans hlt1.le)).trans h11)) h00)) h11)) ((Valuation.map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((by simpa using hM 0 1 : Valued.v (M 0 1) ≤ _).trans hlt1.le)).trans (by simpa using hM 1 0))))

/-- `D.adelicOrderUnits 𝒪` is open in `D.QuatAdelic` for every global order `𝒪`. -/
theorem isOpen_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    IsOpen (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D; let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  obtain ⟨N, hN, hN1, hNI, hNJ, hNK⟩ := exists_nat_mul_basis_mem_order D 𝒪
  let Λ₀ : Set D.AdelicRing := {z | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F}
  let c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hN).unit; let Λ : Set D.AdelicRing := Homeomorph.smul c '' Λ₀
  have hΛo : IsOpen Λ := (Homeomorph.smul c).isOpen_image.mpr (isOpen_and_isCompact_quatIntegral D).1
  have hsub_cont : Continuous (fun y : D.AdelicRing ↦ y - 1) := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro i; have hc := continuous_quatCoord D
    fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one]
    exacts [hc.1.sub continuous_const, hc.2.1.sub continuous_const, hc.2.2.1.sub continuous_const, hc.2.2.2.sub continuous_const]
  let U : Set D.QuatAdelic := {g | (g : D.AdelicRing) - 1 ∈ Λ ∧ ((g⁻¹ : D.QuatAdelic) : D.AdelicRing) - 1 ∈ Λ}
  have hUo : IsOpen U := (hΛo.preimage (hsub_cont.comp Units.continuous_val)).inter (hΛo.preimage (hsub_cont.comp Units.continuous_coe_inv))
  have h1U : (1 : D.QuatAdelic) ∈ U := have h0 : (0 : D.AdelicRing) ∈ Λ := ⟨0, ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩, smul_zero (c : New.𝔸f F)⟩; ⟨by simpa using h0, by simpa using h0⟩
  have hmem_loc (v : New.FinPlace F) {x : D.AdelicRing} (hx : x - 1 ∈ Λ) : quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v := by
    obtain ⟨y, hy, hy_eq⟩ := hx; have hx_eq : x = 1 + (N : New.𝔸f F) • y := by have hcy : (Homeomorph.smul c) y = (N : New.𝔸f F) • y := rfl; rw [← hcy, hy_eq, add_sub_cancel]
    have hterm (a : New.𝔸f F) (ha : a ∈ New.Ô F) (b : D.Carrier) (hb : (N : F) • b ∈ 𝒪.carrier) :
        quatMap (New.evalAt v) (a • ((N : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) b)) ∈ D.localOrder 𝒪 v := by
      have h1 : quatMap (New.evalAt v) (a • ((N : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) b)) =
          algebraMap (New.LocField v) (D.atFinPlace v) (New.evalAt v a) * quatMap (algebraMap F (New.LocField v)) ((N : F) • b) := by
        rw [← Algebra.smul_def]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          [change New.evalAt v (a * ((N : New.𝔸f F) * algebraMap F (New.𝔸f F) b.re)) = New.evalAt v a * algebraMap F (New.LocField v) ((N : F) * b.re);
           change New.evalAt v (a * ((N : New.𝔸f F) * algebraMap F (New.𝔸f F) b.imI)) = New.evalAt v a * algebraMap F (New.LocField v) ((N : F) * b.imI);
           change New.evalAt v (a * ((N : New.𝔸f F) * algebraMap F (New.𝔸f F) b.imJ)) = New.evalAt v a * algebraMap F (New.LocField v) ((N : F) * b.imJ);
           change New.evalAt v (a * ((N : New.𝔸f F) * algebraMap F (New.𝔸f F) b.imK)) = New.evalAt v a * algebraMap F (New.LocField v) ((N : F) * b.imK)] <;>
          (simp only [map_mul, map_natCast]; rfl)
      rw [h1]; exact (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨⟨New.evalAt v a, New.mem_LocInt.mpr (New.mem_Ô.1 ha v)⟩, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨(N : F) • b, hb, rfl⟩))
    have hy_dec : (N : New.𝔸f F) • y = y.re • ((N : New.𝔸f F) • (1 : D.AdelicRing)) + y.imI • ((N : New.𝔸f F) • quatUnitI) +
        y.imJ • ((N : New.𝔸f F) • quatUnitJ) + y.imK • ((N : New.𝔸f F) • quatUnitK) := by conv_lhs => rw [quat_decomp y]; simp only [smul_add, smul_comm (N : New.𝔸f F)]
    rw [hx_eq, map_add, map_one, hy_dec, map_add, map_add, map_add]
    exact (D.localOrder 𝒪 v).add_mem (D.localOrder 𝒪 v).one_mem ((D.localOrder 𝒪 v).add_mem ((D.localOrder 𝒪 v).add_mem
      ((D.localOrder 𝒪 v).add_mem (hterm y.re hy.1 1 hN1) (hterm y.imI hy.2.1 quatUnitI hNI))
      (hterm y.imJ hy.2.2.1 quatUnitJ hNJ)) (hterm y.imK hy.2.2.2 quatUnitK hNK))
  exact isOpen_subgroup_of_mem_nhds_one _ (Filter.mem_of_superset (hUo.mem_nhds h1U) fun g hg v ↦ ⟨hmem_loc v hg.1, hmem_loc v hg.2⟩)

/-- Any subgroup of `GL₂(F_u)` containing `locPrincipalCong u r` (`r > 0`) is open. -/
theorem isOpen_of_locPrincipalCong_le (u : New.FinPlace F)
    (H : Subgroup (GL (Fin 2) (New.LocField u))) {r : ℕ} (hr : 0 < r)
    (hsub : locPrincipalCong u r ≤ H) : IsOpen (H : Set (GL (Fin 2) (New.LocField u))) := by
  let U : Set (GL (Fin 2) (New.LocField u)) := {g | ∀ i j : Fin 2, Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) < WithZero.exp (-(r : ℤ) + 1)}
  have hUo : IsOpen U := by
    rw [show U = ⋂ i : Fin 2, ⋂ j : Fin 2, (fun g : GL (Fin 2) (New.LocField u) ↦ g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ⁻¹'
        {x : New.LocField u | Valued.v x < WithZero.exp (-(r : ℤ) + 1)} from by ext g; simp [U]]
    have hval : Continuous (fun g : GL (Fin 2) (New.LocField u) ↦ (g.val : Fin 2 → Fin 2 → New.LocField u)) := Units.continuous_val
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ (New.isOpen_v_lt u _).preimage (((continuous_apply j).comp ((continuous_apply i).comp hval)).sub continuous_const)
  refine isOpen_subgroup_of_mem_nhds_one H (Filter.mem_of_superset (hUo.mem_nhds fun i j ↦ by simp) fun g hg ↦ hsub ?_)
  have hg_le (i j : Fin 2) : Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ WithZero.exp (-(r : ℤ)) := by
    rcases eq_or_ne (Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j)) 0 with h0 | hne
    · simp [h0]
    · have hlt := hg i j; rw [← WithZero.exp_log hne, WithZero.exp_lt_exp] at hlt; rw [← WithZero.exp_log hne, WithZero.exp_le_exp]; omega
  have hlt1 : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hent (i j : Fin 2) : Valued.v (g.val i j) ≤ 1 := by
    rw [show g.val i j = (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) + (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j by ring]
    exact (Valuation.map_add _ _ _).trans (max_le ((hg_le i j).trans hlt1.le) (by fin_cases i <;> fin_cases j <;> simp))
  obtain ⟨M, hM⟩ := mem_locMaxCompact_of_entries g hent (by rw [show g.val.det = 1 + (g.val.det - 1) by ring, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using (det_sub_one_val_le hr hg_le).trans_lt hlt1), map_one])
  exact ⟨M, hM, hg_le⟩

/-- For `r' > 0` and `U₂ ≤ H`, `locPrincipalCong u r' ≤ locWildLevel u r' H U₂`. -/
theorem locPrincipalCong_le_locWildLevel (u : New.FinPlace F) {r' : ℕ} (hr' : 0 < r')
    {H U₂ : Subgroup (New.LocField u)ˣ} (hU₂_H : U₂ ≤ H)
    (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z) :
    locPrincipalCong u r' ≤ locWildLevel u r' H U₂ hU₂_unit hU₂_cong := by
  rintro g ⟨M, rfl, hg⟩; refine ⟨⟨M, rfl, by simpa using hg 1 0⟩, ?_, hU₂_cong _ (by simpa using hg 1 1)⟩
  obtain ⟨a, haU, ha_eq⟩ := hU₂_cong _ (det_sub_one_val_le hr' hg)
  rw [← (Units.ext ha_eq : a = Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) M))]
  exact hU₂_H haU

/-- A restricted-product subgroup equal to `locMaxCompact` off `S` (where `𝒪` aligns with
`φ⁻¹(M₂(𝓞))`) and open at `S` is open in `D.QuatAdelic`. -/
theorem isOpen_restrictedLevel (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (S : Finset (New.FinPlace F))
    (L_loc : ∀ u, Subgroup (GL (Fin 2) (New.LocField u))) (K : Subgroup D.QuatAdelic)
    (hprod : ∀ g, g ∈ K ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ u, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ L_loc u)
    (hord_off : ∀ u ∉ S, ∀ y ∈ D.localOrder 𝒪 u, ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
      M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u y)
    (hL_off : ∀ u ∉ S, L_loc u = locMaxCompact u)
    (hL_open : ∀ u ∈ S, IsOpen (L_loc u : Set (GL (Fin 2) (New.LocField u)))) :
    IsOpen (K : Set D.QuatAdelic) := by
  have hK_eq : (K : Set D.QuatAdelic) = (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) ∩
      ⋂ u ∈ S, (fun g : D.QuatAdelic ↦ Units.map (φ u).toMonoidHom (D.evalAt u g)) ⁻¹' (L_loc u : Set (GL (Fin 2) (New.LocField u))) := by
    ext g; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, hprod]
    refine and_congr_right fun hg_ord ↦ ⟨fun h u _ ↦ h u, fun h u ↦ ?_⟩
    by_cases hu : u ∈ S
    · exact h u hu
    · rw [hL_off u hu]; obtain ⟨M₁, hM₁⟩ := hord_off u hu _ (hg_ord u).1; obtain ⟨M₂, hM₂⟩ := hord_off u hu _ (hg_ord u).2
      have hmul_id {A B : Matrix (Fin 2) (Fin 2) (New.LocInt u)} {x y : (D.atFinPlace u)ˣ}
          (hA : A.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u x) (hB : B.map (algebraMap (New.LocInt u) (New.LocField u)) = φ u y) (hxy : x * y = 1) : A * B = 1 :=
        Matrix.ext fun i j ↦ Subtype.val_injective (by have h := congrFun (congrFun (by rw [Matrix.map_mul, hA, hB, ← map_mul, ← Units.val_mul, hxy, Units.val_one, map_one] : (A * B).map (algebraMap (New.LocInt u) (New.LocField u)) = 1) i) j; change ((A * B) i j : New.LocField u) = (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j at h; by_cases hij : i = j <;> simpa [hij, Matrix.one_apply] using h)
      exact ⟨⟨M₁, M₂, hmul_id hM₁ hM₂ (by rw [← map_mul, mul_inv_cancel, map_one]), hmul_id hM₂ hM₁ (by rw [← map_mul, inv_mul_cancel, map_one])⟩, Units.ext hM₁⟩
  rw [hK_eq]; exact (isOpen_adelicOrderUnits D 𝒪).inter (S.finite_toSet.isOpen_biInter fun u hu ↦ (hL_open u hu).preimage (continuous_evalAt_loc D u (φ u)))

/-- A restricted-product subgroup has exact `u`-component `L_loc u` when `L_loc u ⊆ localOrder`. -/
theorem isLocalLevelAt_of_restrictedLevel (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (L_loc : ∀ u, Subgroup (GL (Fin 2) (New.LocField u))) (K : Subgroup D.QuatAdelic)
    (hprod : ∀ g, g ∈ K ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ u, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ L_loc u)
    (u : New.FinPlace F) (hord : ∀ g ∈ L_loc u, (φ u).symm g.val ∈ D.localOrder 𝒪 u) :
    IsLocalLevelAt D K u (φ u) (L_loc u) := by
  refine ⟨fun g hg ↦ (hprod _).mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun k hk ↦ ((hprod k).mp hk).2 u⟩
  · by_cases hw : w = u
    · subst hw; rw [evalAt_singleQuatUnit_self, ← map_inv, evalAt_singleQuatUnit_self]; exact ⟨hord g hg, hord g⁻¹ (inv_mem hg)⟩
    · rw [evalAt_singleQuatUnit_ne D hw, ← map_inv, evalAt_singleQuatUnit_ne D hw]; exact ⟨(D.localOrder 𝒪 w).one_mem, (D.localOrder 𝒪 w).one_mem⟩
  · by_cases hw : w = u
    · subst hw; rw [evalAt_singleQuatUnit_self, show Units.map (φ w).toMonoidHom (Units.map (φ w).symm.toMonoidHom g) = g from Units.ext (by simp)]; exact hg
    · rw [evalAt_singleQuatUnit_ne D hw, map_one]; exact (L_loc w).one_mem

/-- For open `K` and open-kernel `ω`, some `locPrincipalCong u m` (`m > 0`) embeds into `K` at `u`
and kills `ω ∘ locIdele u` on scalars. -/
theorem exists_principalCong_mem_open (D : QuatAlg F) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K : Subgroup D.QuatAdelic) (hK : IsOpen (K : Set D.QuatAdelic))
    (ω : (New.𝔸f F)ˣ →* ℂˣ) (hω : IsOpen (ω.ker : Set (New.𝔸f F)ˣ)) :
    ∃ m : ℕ, 0 < m ∧
      (∀ g ∈ locPrincipalCong u m, D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g) ∈ K) ∧
      (∀ z : (New.LocField u)ˣ,
        Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locPrincipalCong u m →
          ω (New.locIdele u z) = 1) := by
  obtain ⟨W₁, hW₁, hW₁_sub⟩ := units_nhds_one_mem ((hK.preimage (continuous_quatLocEmb D u φ_u)).mem_nhds (by simp))
  let W₁' : Set (Fin 2 → Fin 2 → New.LocField u) := Matrix.of ⁻¹' W₁
  have ht_ex : ∃ t : Fin 2 → Set (Fin 2 → New.LocField u), (∀ i, t i ∈ nhds (fun j ↦ (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j)) ∧ Set.univ.pi t ⊆ W₁' := by
    have hW₁' : W₁' ∈ nhds (fun i j ↦ (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) := hW₁
    rw [nhds_pi, Filter.mem_pi] at hW₁'; obtain ⟨_, _, t, ht, ht_sub⟩ := hW₁'; exact ⟨t, ht, fun f hf ↦ ht_sub fun i _ ↦ hf i trivial⟩
  obtain ⟨t, ht, ht_sub⟩ := ht_ex
  have hs_ex (i : Fin 2) : ∃ s : Fin 2 → Set (New.LocField u), (∀ j, s j ∈ nhds ((1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j)) ∧ Set.univ.pi s ⊆ t i := by
    have hti := ht i; rw [nhds_pi, Filter.mem_pi] at hti; obtain ⟨_, _, s, hs, hs_sub⟩ := hti; exact ⟨s, hs, fun f hf ↦ hs_sub fun j _ ↦ hf j trivial⟩
  choose s hs hs_sub using hs_ex
  have hm_ij (i j : Fin 2) : ∃ m : ℕ, 0 < m ∧ ∀ x : New.LocField u,
      Valued.v (x - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ WithZero.exp (-(m : ℤ)) → x ∈ s i j := by
    obtain ⟨m, hm_pos, hm_sub⟩ := exists_mem_nhds_val_le_exp
      ((continuous_id.add continuous_const : Continuous fun x : New.LocField u ↦
        x + ((1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j - 1)).continuousAt.preimage_mem_nhds (by simpa using hs i j))
    exact ⟨m, hm_pos, fun x hx ↦ by simpa [sub_add_cancel] using hm_sub (x - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j + 1) (by simpa using hx)⟩
  choose m_ij hm_ij_pos hm_ij_sub using hm_ij
  let m₁ : ℕ := max (max (m_ij 0 0) (m_ij 0 1)) (max (m_ij 1 0) (m_ij 1 1))
  have hloc_idele_cont : Continuous (New.locIdele u) := Units.continuous_iff.mpr
    ⟨continuous_const.add ((New.continuous_singleAdele u).comp (Units.continuous_val.sub continuous_const)),
     continuous_const.add ((New.continuous_singleAdele u).comp (Units.continuous_coe_inv.sub continuous_const))⟩
  obtain ⟨W₂, hW₂, hW₂_sub⟩ := units_nhds_one_mem ((hω.preimage hloc_idele_cont).mem_nhds (by simp))
  obtain ⟨m₂, hm₂_pos, hm₂_sub⟩ := exists_mem_nhds_val_le_exp hW₂; let m : ℕ := max m₁ m₂
  refine ⟨m, lt_of_lt_of_le (lt_of_lt_of_le (hm_ij_pos 0 0) (le_trans (le_max_left _ _) (le_max_left _ _))) (le_max_left _ _), fun g hg ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem (x : GL (Fin 2) (New.LocField u)) (hx : x ∈ locPrincipalCong u m) : x.val ∈ W₁ := by
      obtain ⟨_, _, hx_ent⟩ := hx; refine ht_sub fun i _ ↦ hs_sub i fun j _ ↦ hm_ij_sub i j (x.val i j)
        ((hx_ent i j).trans (WithZero.exp_le_exp.mpr (Int.neg_le_neg (Int.ofNat_le.mpr (le_trans (by fin_cases i <;> fin_cases j <;> first | exact le_trans (le_max_left _ _) (le_max_left _ _) | exact le_trans (le_max_right _ _) (le_max_left _ _) | exact le_trans (le_max_left _ _) (le_max_right _ _) | exact le_trans (le_max_right _ _) (le_max_right _ _) : m_ij i j ≤ m₁) (le_max_left m₁ m₂))))))
    exact hW₁_sub g (hmem g hg) (hmem g⁻¹ (inv_mem hg))
  · have hmem_sc (w : (New.LocField u)ˣ) (hw : Matrix.GeneralLinearGroup.scalar (Fin 2) w ∈ locPrincipalCong u m) : w.val ∈ W₂ := by
      obtain ⟨_, _, hw_ent⟩ := hw; have h00 := hw_ent 0 0; simp only [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply_eq] at h00
      exact hm₂_sub w.val (h00.trans (WithZero.exp_le_exp.mpr (Int.neg_le_neg (Int.ofNat_le.mpr (le_max_right m₁ m₂)))))
    exact hW₂_sub z (hmem_sc z hz) (hmem_sc z⁻¹ (by simpa [map_inv] using (locPrincipalCong u m).inv_mem hz))

/-- A restricted-product subgroup `K'` lies in open `K` (maximal compact off `S`) when
`L_loc u ≤ locMaxCompact u` off `S` and `L_loc u` embeds into `K` at `S`. -/
theorem restrictedLevel_le_of_isOpen (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (S : Finset (New.FinPlace F)) (K : Subgroup D.QuatAdelic) (hK : IsOpen (K : Set D.QuatAdelic))
    (hmax_off : ∀ u ∉ S, IsMaximalCompactAt D K u (φ u))
    (L_loc : ∀ u, Subgroup (GL (Fin 2) (New.LocField u))) (K' : Subgroup D.QuatAdelic)
    (hprod : ∀ g, g ∈ K' ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ u, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ L_loc u)
    (hL_off : ∀ u ∉ S, L_loc u ≤ locMaxCompact u)
    (hL_S : ∀ u ∈ S, ∀ g ∈ L_loc u, D.singleQuatUnit u (Units.map (φ u).symm.toMonoidHom g) ∈ K) :
    K' ≤ K := by
  classical
  let Λ₀ : Set D.AdelicRing := {z | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F}
  have hC₀ : IsCompact {u : D.QuatAdelic | 1 • (u : D.AdelicRing) ∈ Λ₀ ∧ ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) ∈ Λ₀} :=
    isCompact_quatAdelic_setOf D (isOpen_and_isCompact_quatIntegral D).2 (isOpen_and_isCompact_quatIntegral D).2 one_ne_zero
  have hcov : {u : D.QuatAdelic | 1 • (u : D.AdelicRing) ∈ Λ₀ ∧ ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) ∈ Λ₀} \ (K : Set D.QuatAdelic) ⊆ ⋃ u : New.FinPlace F, {x : D.QuatAdelic | D.evalAt u x ≠ 1} := fun x ⟨_, hxK⟩ ↦ by
    by_contra h; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h; exact hxK ((eq_of_forall_evalAt D fun u ↦ (h u).trans (map_one _).symm) ▸ K.one_mem)
  have hopen_ne (u : New.FinPlace F) : IsOpen {x : D.QuatAdelic | D.evalAt u x ≠ 1} := by
    have hc := continuous_quatCoord D; have hv : Continuous (fun x : D.QuatAdelic ↦ (x : D.AdelicRing)) := Units.continuous_val
    rw [show {x : D.QuatAdelic | D.evalAt u x ≠ 1} = (fun x : D.QuatAdelic ↦ (New.evalAt u x.val.re, New.evalAt u x.val.imI, New.evalAt u x.val.imJ, New.evalAt u x.val.imK)) ⁻¹' {(1, 0, 0, 0)}ᶜ from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq, ne_eq]
      exact not_congr ⟨fun h ↦ ⟨congrArg (fun q : (D.atFinPlace u)ˣ ↦ q.val.re) h, congrArg (fun q : (D.atFinPlace u)ˣ ↦ q.val.imI) h, congrArg (fun q : (D.atFinPlace u)ˣ ↦ q.val.imJ) h, congrArg (fun q : (D.atFinPlace u)ˣ ↦ q.val.imK) h⟩, fun ⟨a, b, c, d⟩ ↦ Units.ext (QuaternionAlgebra.ext a b c d)⟩]
    exact isClosed_singleton.isOpen_compl.preimage (((New.continuous_evalAt u).comp (hc.1.comp hv)).prodMk (((New.continuous_evalAt u).comp (hc.2.1.comp hv)).prodMk (((New.continuous_evalAt u).comp (hc.2.2.1.comp hv)).prodMk ((New.continuous_evalAt u).comp (hc.2.2.2.comp hv)))))
  obtain ⟨T₀, hT₀⟩ := (hC₀.diff hK).elim_finite_subcover _ hopen_ne hcov; intro g hg
  have hsingle_mem (u : New.FinPlace F) : D.singleQuatUnit u (D.evalAt u g) ∈ K := by
    rw [← show Units.map (φ u).symm.toMonoidHom (Units.map (φ u).toMonoidHom (D.evalAt u g)) = D.evalAt u g from Units.ext (by simp)]
    by_cases hu : u ∈ S
    · exact hL_S u hu _ (((hprod g).mp hg).2 u)
    · obtain ⟨M, hM⟩ := hL_off u hu (((hprod g).mp hg).2 u); rw [← hM]; exact (hmax_off u hu).1 M
  let ginv : D.QuatAdelic := g⁻¹
  have hfin_int : {w : New.FinPlace F | ¬ (g.val.re w ∈ New.LocInt w ∧ g.val.imI w ∈ New.LocInt w ∧ g.val.imJ w ∈ New.LocInt w ∧ g.val.imK w ∈ New.LocInt w ∧
      ginv.val.re w ∈ New.LocInt w ∧ ginv.val.imI w ∈ New.LocInt w ∧ ginv.val.imJ w ∈ New.LocInt w ∧ ginv.val.imK w ∈ New.LocInt w)}.Finite := by
    rw [← Filter.eventually_cofinite]; exact g.val.re.2.and (g.val.imI.2.and (g.val.imJ.2.and (g.val.imK.2.and (ginv.val.re.2.and (ginv.val.imI.2.and (ginv.val.imJ.2.and ginv.val.imK.2))))))
  let T : Finset (New.FinPlace F) := T₀ ∪ hfin_int.toFinset
  let P : D.QuatAdelic := (T.toList.map fun u ↦ D.singleQuatUnit u (D.evalAt u g)).prod; let h_T : D.QuatAdelic := g⁻¹ * P
  have heval_list (L : List (New.FinPlace F)) (hnd : L.Nodup) (w : New.FinPlace F) :
      D.evalAt w (L.map fun u ↦ D.singleQuatUnit u (D.evalAt u g)).prod = if w ∈ L then D.evalAt w g else 1 := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons, map_mul, ih hnd.2]; by_cases hwa : w = a
      · subst hwa; simp [evalAt_singleQuatUnit_self, hnd.1]
      · rw [evalAt_singleQuatUnit_ne D hwa, one_mul]; simp [hwa]
  have heval_hT (w : New.FinPlace F) : D.evalAt w h_T = if w ∈ T then 1 else D.evalAt w g⁻¹ := by
    simp only [h_T, P, map_mul, map_inv, heval_list T.toList T.nodup_toList w, Finset.mem_toList]; split_ifs <;> simp
  have hmem_int (x : D.QuatAdelic) (hx_in : ∀ w ∈ T, D.evalAt w x = 1) (hx_out : ∀ w ∉ T, D.evalAt w x = D.evalAt w g ∨ D.evalAt w x = D.evalAt w g⁻¹) : (x : D.AdelicRing) ∈ Λ₀ := by
    have hw_int (w : New.FinPlace F) : x.val.re w ∈ New.LocInt w ∧ x.val.imI w ∈ New.LocInt w ∧ x.val.imJ w ∈ New.LocInt w ∧ x.val.imK w ∈ New.LocInt w := by
      have hof {q : (D.atFinPlace w)ˣ} (hq : D.evalAt w x = q) (hr : (q : D.atFinPlace w).re ∈ New.LocInt w) (hi : (q : D.atFinPlace w).imI ∈ New.LocInt w) (hj : (q : D.atFinPlace w).imJ ∈ New.LocInt w) (hk : (q : D.atFinPlace w).imK ∈ New.LocInt w) :
          x.val.re w ∈ New.LocInt w ∧ x.val.imI w ∈ New.LocInt w ∧ x.val.imJ w ∈ New.LocInt w ∧ x.val.imK w ∈ New.LocInt w := by
        have h1 := congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w)) hq
        have hre : x.val.re w = (q : D.atFinPlace w).re := congrArg QuaternionAlgebra.re h1; have himI : x.val.imI w = (q : D.atFinPlace w).imI := congrArg QuaternionAlgebra.imI h1
        have himJ : x.val.imJ w = (q : D.atFinPlace w).imJ := congrArg QuaternionAlgebra.imJ h1; have himK : x.val.imK w = (q : D.atFinPlace w).imK := congrArg QuaternionAlgebra.imK h1
        rw [hre, himI, himJ, himK]; exact ⟨hr, hi, hj, hk⟩
      by_cases hw : w ∈ T
      · exact hof (hx_in w hw) (by simp) (by simp) (by simp) (by simp)
      · have hhw := not_not.mp (mt (fun h ↦ Finset.mem_union_right _ (hfin_int.mem_toFinset.mpr h)) hw)
        rcases hx_out w hw with h | h <;> [exact hof h hhw.1 hhw.2.1 hhw.2.2.1 hhw.2.2.2.1; exact hof h hhw.2.2.2.2.1 hhw.2.2.2.2.2.1 hhw.2.2.2.2.2.2.1 hhw.2.2.2.2.2.2.2]
    exact ⟨New.mem_Ô.mpr fun w ↦ New.mem_LocInt.mp (hw_int w).1, New.mem_Ô.mpr fun w ↦ New.mem_LocInt.mp (hw_int w).2.1, New.mem_Ô.mpr fun w ↦ New.mem_LocInt.mp (hw_int w).2.2.1, New.mem_Ô.mpr fun w ↦ New.mem_LocInt.mp (hw_int w).2.2.2⟩
  have hh_T_mem_K : h_T ∈ K := by
    by_contra hh_not; obtain ⟨u, huT₀, hu_ne⟩ := Set.mem_iUnion₂.mp (hT₀ ⟨⟨by rw [one_smul]; exact hmem_int h_T (fun w hw ↦ by simp [heval_hT, hw]) (fun w hw ↦ Or.inr (by simp [heval_hT, hw])),
      hmem_int h_T⁻¹ (fun w hw ↦ by simp [map_inv, heval_hT, hw]) (fun w hw ↦ Or.inl (by simp [map_inv, heval_hT, hw]))⟩, hh_not⟩)
    have huT : u ∈ T := Finset.mem_union_left _ huT₀; exact hu_ne ((heval_hT u).trans (by split_ifs; rfl))
  rw [show g = P * h_T⁻¹ by simp [h_T]]; exact K.mul_mem (K.list_prod_mem fun x hx ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; exact hsingle_mem u) (K.inv_mem hh_T_mem_K)

end AdelicLevels

end Lib.HilbertGalois.BaseChange
