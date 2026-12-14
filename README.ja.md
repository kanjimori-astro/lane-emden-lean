# レーン・エムデン方程式の Lean 4 形式化

[English](README.md) · [最終定理](LaneEmden/MainTheorem.lean) · [使用例](CheckMain.lean) · [公理検査](Audit.lean)

任意の実数 $n$ に対し、レーン・エムデン方程式

$$
\theta''(x)+\frac{2}{x}\theta'(x)+\theta(x)^n=0,
\qquad \theta(0)=1,\quad \theta'(0)=0
$$

の中心正則解が原点の関数芽として一意に存在することを証明する。この解が初等的であること、$\mathbb{C}(x)$ 上のリウヴィル関数であること、$n\in\{0,1,5\}$ は同値である。

## まず確認する定理

```lean
import LaneEmden
open LaneEmden.Plane

#check laneEmdenComplete
#check thetaClassification
#print axioms LaneEmden.Plane.laneEmdenComplete
```

- [laneEmdenComplete](LaneEmden/MainTheorem.lean) は、指数だけを入力にとる。中心正則解の存在、一意性、偶関数性、実係数の級数展開、剰余評価、初等性とリウヴィル性の分類を含む。
- [centralGerm_unique](LaneEmden/Conclusion.lean) は原点での一意性を `∃!` で述べる。そこで得られる解の芽が `theta n` である。
- [thetaComparison](LaneEmden/MainTheorem.lean) は、初等式との比較点を原点以外にも選べる場合と原点で比較する場合の判定が一致することを示す。

## 検証方法

[elan](https://lean-lang.org/install/) を導入した環境で、リポジトリのルートから以下を実行する。Lean と Mathlib は v4.36.0 に固定しており、初回は依存パッケージの取得にネットワーク接続が必要となる。

```sh
lake exe cache get
lake build LaneEmden
lake env lean -DwarningAsError=true CheckMain.lean
lake env lean -DwarningAsError=true Audit.lean
```

[GitHub Actions](.github/workflows/lean.yml) は [imports.txt](imports.txt) にある Mathlib モジュールとその依存先のキャッシュを取得し、証明と使用例を検査する。[公理検査](scripts/check_axioms.py) は `Audit.lean` に列挙した宣言について、依存する公理が `propext`、`Classical.choice`、`Quot.sound` の範囲内にあることを確認する。新しい公開定理は `Audit.lean` に追加する。

## 定義と適用範囲

[Central](LaneEmden/Disc.lean) は原点を中心とする複素円板での条件を与える。$|\theta-1|<1$ により複素べきの枝が定まり、微分方程式は原点を除く各点で成立する。結論は原点近傍での局所解に関するものである。

初等関数芽の定義は [Canonical](LaneEmden/Canonical.lean) と [Branches](LaneEmden/Branches.lean) にある。リウヴィル関数芽の定義は [Necessity](LaneEmden/Necessity.lean) と [Tower](LaneEmden/Tower.lean) にある。拡大体を存在量化する定義では台集合を Lean の `Type` に置く。非存在を示す [Central.necessaryIndices](LaneEmden/Main.lean) は任意の宇宙レベルで利用できる。

本形式化では証明コードの作成に OpenAI の ChatGPT を広く使用した。Lean が検証するのは各定義のもとでの命題であり、定義や数学的解釈についての検討も歓迎する。
