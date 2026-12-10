module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux2
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux3

/-!
# Local Hecke operator powers, uniformizer independence, and group-ring lifts

* `quatHeckeOp_wild_pow`: `(U_{u, x})^M = quatHeckeOp (diag(x^M, 1)) K` at `locWildLevel`;
* `quatHeckeU_locK1_pow`: `(U_w)^M = quatHeckeOp (diag(x_L^M, 1)) K` at `locK1` for any
  uniformizer `x_L`;
* `exists_monoidAlgebra_of_distinct_hecke`: a product of Hecke operators at distinct places acts
  via a group-ring element whose `cosetFn` is the exact double-coset indicator of `quatFinProd`;
* `quatHeckeT_pow_split_expansion`: at a split unramified place, `T_u^n` and `T_w^n` expand as
  matching finite `ℂ`-linear combinations of double-coset Hecke operators.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section HeckeOps

variable {F L : Type} [Field F] [NumberField F]

/-- Power law for `quatHeckeOp (diag(x, 1)) K` at `locWildLevel u r' H U₂` (`r' > 0`, `M ≥ 1`). -/
theorem quatHeckeOp_wild_pow {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {r' : ℕ} (hr' : 0 < r') {H U₂ : Subgroup (New.LocField u)ˣ}
    (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    (hlev : IsLocalLevelAt D K u φ_u (locWildLevel u r' H U₂ hU₂_unit hU₂_cong))
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) {M : ℕ} (_ : 1 ≤ M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ M) f =
      quatHeckeOp (D.diagAtPlace u φ_u (x ^ M) 1) K f :=
  heckeOpsAux_quatHeckeOp_wild_pow hr' hU₂_unit hU₂_cong hlev hx ‹_› hf

/-- Power law and uniformizer independence for `quatHeckeU` at `locK1 w r` (`r > 0`, `M ≥ 1`):
works for ANY uniformizer `x_L` (e.g. `S.x_L` vs `New.uniformizer w_v`). -/
theorem quatHeckeU_locK1_pow {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {w : New.FinPlace F}
    {φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {r : ℕ} (hr : 0 < r) (hlev : IsLocalLevelAt D K w φ_w (locK1 w r))
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {M : ℕ} (hM : 1 ≤ M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    (quatHeckeU D w φ_w K ^ M) f = quatHeckeOp (D.diagAtPlace w φ_w (x_L ^ M) 1) K f :=
  heckeOpsAux_quatHeckeU_locK1_pow hr hlev hx_L hM hf

/-- A product of Hecke operators at pairwise distinct places `l` acts on right-`K`-invariant
functions via a single group-ring element whose `cosetFn` is the exact double-coset indicator of
`K * {quatFinProd D φ l.toFinset g₀} * K` (and distinct-place operators commute). -/
theorem exists_monoidAlgebra_of_distinct_hecke {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (hlev : ∀ u, IsLocalLevelAt D K u (φ u) (K_loc u))
    (hopen : ∀ u, IsOpen (K_loc u : Set (GL (Fin 2) (New.LocField u))))
    (hcomp : ∀ u, IsCompact (K_loc u : Set (GL (Fin 2) (New.LocField u))))
    (l : List (New.FinPlace F)) (hl : l.Nodup)
    (g₀ : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    ∃ a : MonoidAlgebra ℂ D.QuatAdelic,
      (∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
        open scoped Classical in
        if q.out ∈ (K : Set D.QuatAdelic) * {quatFinProd D φ l.toFinset g₀} * (K : Set D.QuatAdelic)
        then 1 else 0) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V},
        (∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) →
        (l.map fun u ↦ quatHeckeOp (quatLocEmb D u (φ u) (g₀ u)) K).prod f =
          (New.rightRegular ℂ D.QuatAdelic V).asAlgebraHom a f :=
  heckeOpsAux_exists_monoidAlgebra_of_distinct_hecke φ K_loc hlev hopen hcomp l hl g₀

variable [Field L] [NumberField L] [Algebra F L]

/-- At a split unramified place `u` with `w` above `u`, `T_u^n` and `T_w^n` expand as matching
finite `ℂ`-linear combinations of double-coset Hecke operators. -/
theorem quatHeckeT_pow_split_expansion {D : QuatAlg F} {K_F : Subgroup D.QuatAdelic}
    {K_L : Subgroup (baseChangeQuat D L).QuatAdelic}
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (hbij : Function.Bijective (New.locMap (algebraMap F L) hw))
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hK_F : IsMaximalCompactAt D K_F u φ_u)
    (hK_L : IsMaximalCompactAt (baseChangeQuat D L) K_L w (baseChangeFinSplit D hw φ_u)) (n : ℕ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (g₀ : Fin m → GL (Fin 2) (New.LocField u)),
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V},
        (∀ k ∈ K_F, ∀ g : D.QuatAdelic, f (g * k) = f g) →
        (quatHeckeT D u φ_u K_F ^ n) f =
          ∑ j : Fin m, c j • quatHeckeOp (quatLocEmb D u φ_u (g₀ j)) K_F f) ∧
      (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : (baseChangeQuat D L).QuatAdelic → V},
        (∀ k ∈ K_L, ∀ g : (baseChangeQuat D L).QuatAdelic, f (g * k) = f g) →
        (quatHeckeT (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u) K_L ^ n) f =
          ∑ j : Fin m, c j • quatHeckeOp (quatLocEmb (baseChangeQuat D L) w
            (baseChangeFinSplit D hw φ_u)
            (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (g₀ j))) K_L f) := by
  classical
  let : Fintype (New.ResField w) := Fintype.ofFinite _
  let ι := New.locMap (algebraMap F L) hw
  let e_ring : New.LocField u ≃+* New.LocField w := RingEquiv.ofBijective ι hbij
  let e_GL : GL (Fin 2) (New.LocField u) ≃* GL (Fin 2) (New.LocField w) :=
    { toFun := Matrix.GeneralLinearGroup.map e_ring.toRingHom
      invFun := Matrix.GeneralLinearGroup.map e_ring.symm.toRingHom
      left_inv := fun g ↦ Units.ext <| Matrix.ext fun i j ↦ e_ring.symm_apply_apply _
      right_inv := fun g ↦ Units.ext <| Matrix.ext fun i j ↦ e_ring.apply_symm_apply _
      map_mul' := fun _ _ ↦ map_mul _ _ _ }
  have hv_eq : ∀ y : New.LocField u, Valued.v (ι y) = Valued.v y :=
    New.v_locMap_eq_of_isUnit_log (algebraMap F L) hw
      ⟨e_ring.symm (New.uniformizer w).val, by
        rw [show ι (e_ring.symm (New.uniformizer w).val) = (New.uniformizer w).val from
          e_ring.apply_symm_apply _, New.v_uniformizer, WithZero.log_exp]; exact isUnit_one.neg⟩
  have hmap_K : (locMaxCompact u).map e_GL.toMonoidHom = locMaxCompact w := by
    ext g; simp only [Subgroup.mem_map]
    refine ⟨?_, fun hg ↦ ⟨e_GL.symm g, ?_, e_GL.apply_symm_apply g⟩⟩
    · rintro ⟨g₀, hg₀, rfl⟩
      obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact hg₀
      refine mem_locMaxCompact_of_entries _ (fun i j ↦ ?_) ?_
      · simpa [e_GL, e_ring, hv_eq] using hent i j
      · have hdet_eq : (e_GL.toMonoidHom g₀).val.det = ι g₀.val.det := by
          simp [e_GL, e_ring, Matrix.det_fin_two]
        rw [hdet_eq, hv_eq, hdet]
    · obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact hg
      have he_symm : ∀ z, ι (e_ring.symm z) = z := e_ring.apply_symm_apply
      refine mem_locMaxCompact_of_entries _ (fun i j ↦ ?_) ?_
      · rw [← hv_eq]; simpa [e_GL, e_ring, he_symm] using hent i j
      · have hdet_eq : ι (e_GL.symm g).val.det = g.val.det := by
          simp [e_GL, e_ring, Matrix.det_fin_two, he_symm]
        rw [← hv_eq, hdet_eq, hdet]
  have hfin_u : ∀ g, Finite (DecompQuotient (locMaxCompact u) (locMaxCompact u) g) := fun g ↦
    heckeOpsAux_finite_decompQuotient_loc (heckeOpsAux_isOpen_isCompact_locMaxCompact u).1
      (heckeOpsAux_isOpen_isCompact_locMaxCompact u).2 g
  have hfin_w : ∀ g, Finite (DecompQuotient (locMaxCompact w) (locMaxCompact w) g) := fun g ↦
    heckeOpsAux_finite_decompQuotient_loc (heckeOpsAux_isOpen_isCompact_locMaxCompact w).1
      (heckeOpsAux_isOpen_isCompact_locMaxCompact w).2 g
  have hlev_F := isLocalLevelAt_of_isMaximalCompactAt hK_F
  have hlev_L := isLocalLevelAt_of_isMaximalCompactAt hK_L
  let ϖ_u := TauCeti.diagGL ![New.uniformizer u, (1 : (New.LocField u)ˣ)]
  have hT_L : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {f : (baseChangeQuat D L).QuatAdelic → V},
      (∀ k ∈ K_L, ∀ g, f (g * k) = f g) →
      quatHeckeT (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u) K_L f =
        quatHeckeOp (quatLocEmb (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u)
          (e_GL ϖ_u)) K_L f := by
    intro V _ _ f hf
    let x_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer u)
    have hx_w : Valued.v x_w.val = WithZero.exp (-1) := by
      simp [x_w, hv_eq]
    have hmap_ϖ : e_GL ϖ_u = TauCeti.diagGL ![x_w, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e_GL, e_ring, ϖ_u, x_w]
    rw [hmap_ϖ]
    change quatHeckeOp (quatLocEmb (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u)
      (TauCeti.diagGL ![New.uniformizer w, 1])) K_L f = _
    obtain ⟨hm1, hc1, hi1⟩ := locMaxCompact_tame_coset_reps w (New.v_uniformizer w)
    let z : (New.LocField w)ˣ := x_w * (New.uniformizer w)⁻¹
    have hz_val : Valued.v z.val = 1 := by
      simp [z, Valuation.map_mul, map_inv₀, New.v_uniformizer, hx_w, ← WithZero.exp_add]
    have hz_mem : TauCeti.diagGL ![z, 1] ∈ locMaxCompact w := mem_locMaxCompact_of_entries _
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hz_val.le])
      (by simp [hz_val])
    have hzw : TauCeti.diagGL ![z, 1] * TauCeti.diagGL ![New.uniformizer w, 1] =
        TauCeti.diagGL ![x_w, 1] := by
      rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp [z]
    rw [quatHeckeOp_eq_sum_of_local_reps hlev_L hm1 hc1 hi1 hf,
      quatHeckeOp_eq_sum_of_local_reps hlev_L
        (fun o ↦ let ⟨k₁, hk₁, k₂, hk₂, heq⟩ := hm1 o
          ⟨k₁ * (TauCeti.diagGL ![z, 1])⁻¹, mul_mem hk₁ (inv_mem hz_mem), k₂, hk₂,
            by rw [heq, ← hzw]; group⟩)
        (fun k hk ↦ let ⟨o, ho⟩ := hc1 (k * TauCeti.diagGL ![z, 1]) (mul_mem hk hz_mem)
          ⟨o, by rwa [mul_assoc _ (TauCeti.diagGL ![z, 1]), hzw] at ho⟩)
        hi1 hf]
  have hcov_max : ∀ (g : GL (Fin 2) (New.LocField w)) (k : GL (Fin 2) (New.LocField w)),
      k ∈ locMaxCompact w → ∃ v : DecompQuotient (locMaxCompact w) (locMaxCompact w) g,
        ((v.out : GL (Fin 2) (New.LocField w)) * g)⁻¹ * (k * g) ∈ locMaxCompact w := fun g k hk ↦ by
    let v : DecompQuotient (locMaxCompact w) (locMaxCompact w) g := QuotientGroup.mk ⟨k, hk⟩
    have hq := conj_mem_of_stabilizer g ⟨_, QuotientGroup.eq.mp (QuotientGroup.out_eq' v)⟩
    exact ⟨v, by simpa [mul_assoc] using hq⟩
  induction n with
  | zero =>
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun hf ↦ ?_, fun hf ↦ ?_⟩ <;>
      simpa using (heckeOpsAux_quatHeckeOp_one_eq_self hf).symm
  | succ n ih =>
    obtain ⟨m, c, g₀, ih_F, ih_L⟩ := ih
    choose m' c' h' hmul using fun j : Fin m ↦
      heckeOpsAux_heckeOp_mul_expansion (locMaxCompact u) hfin_u ϖ_u (g₀ j)
    let e_fin := Fintype.equivFin (Σ j : Fin m, Fin (m' j))
    refine ⟨Fintype.card (Σ j : Fin m, Fin (m' j)),
      fun r ↦ c (e_fin.symm r).1 * c' (e_fin.symm r).1 (e_fin.symm r).2,
      fun r ↦ h' (e_fin.symm r).1 (e_fin.symm r).2, ?_, ?_⟩
    · intro V _ _ f hf
      rw [pow_succ', mul_apply_eq_comp, ih_F hf, map_sum]
      simp_rw [map_smul, show quatHeckeT D u φ_u K_F =
        quatHeckeOp (quatLocEmb D u φ_u ϖ_u) K_F from rfl]
      have hterm : ∀ j : Fin m, quatHeckeOp (quatLocEmb D u φ_u ϖ_u) K_F
          (quatHeckeOp (quatLocEmb D u φ_u (g₀ j)) K_F f) =
          ∑ k : Fin (m' j), c' j k • quatHeckeOp (quatLocEmb D u φ_u (h' j k)) K_F f := fun j ↦
        hmul j hlev_F (MulEquiv.refl _) (by ext z; simp) hf
      simp_rw [hterm, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_sigma (f := fun p : (Σ j : Fin m, Fin (m' j)) ↦
        (c p.1 * c' p.1 p.2) • quatHeckeOp (quatLocEmb D u φ_u (h' p.1 p.2)) K_F f)]
      exact Fintype.sum_equiv e_fin _ _ fun p ↦ by rw [e_fin.symm_apply_apply p]
    · intro V _ _ f hf
      rw [pow_succ', mul_apply_eq_comp, ih_L hf, map_sum]
      simp_rw [map_smul]
      have he_eq : ∀ g : GL (Fin 2) (New.LocField u),
          e_GL g = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g := fun _ ↦ rfl
      have hterm : ∀ j : Fin m,
          quatHeckeT (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u) K_L
            (quatHeckeOp (quatLocEmb (baseChangeQuat D L) w (baseChangeFinSplit D hw φ_u)
              (e_GL (g₀ j))) K_L f) =
          ∑ k : Fin (m' j), c' j k • quatHeckeOp (quatLocEmb (baseChangeQuat D L) w
            (baseChangeFinSplit D hw φ_u) (e_GL (h' j k))) K_L f := by
        intro j
        have := hfin_w (e_GL (g₀ j))
        let : Fintype (DecompQuotient (locMaxCompact w) (locMaxCompact w) (e_GL (g₀ j))) :=
          Fintype.ofFinite _
        have hj_inv :=
          heckeOpsAux_quatHeckeOp_right_inv_of_local_reps hlev_L (hcov_max (e_GL (g₀ j))) hf
        rw [hT_L hj_inv]
        exact hmul j hlev_L e_GL hmap_K hf
      simp_rw [← he_eq, hterm, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_sigma (f := fun p : (Σ j : Fin m, Fin (m' j)) ↦
        (c p.1 * c' p.1 p.2) • quatHeckeOp (quatLocEmb (baseChangeQuat D L) w
          (baseChangeFinSplit D hw φ_u) (e_GL (h' p.1 p.2))) K_L f)]
      exact Fintype.sum_equiv e_fin _ _ fun p ↦ by rw [e_fin.symm_apply_apply p, he_eq]

end HeckeOps

end Lib.HilbertGalois.BaseChange
