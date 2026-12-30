#!/bin/bash
set -e
B=$PWD; D=$B/research/atg/continuation/C3137_C3144/L3141
H=$B/../recovered-cache/unpacked/seven-2417/olean
C=$B/research/atg/continuation/C2641_C2648/L2645
U=$B/research/atg/continuation/C2673_C2680/L2677
L=$B/research/atg/continuation/C2665_C2672/L2669
P=$B/research/atg/continuation/C2681_C2688/L2685
Q=$B/research/atg/continuation/C2689_C2696/L2693
R=$B/research/atg/continuation/C2697_C2704/L2701
S=$B/research/atg/continuation/C2705_C2712/L2709
MP=$(find "$B/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d | paste -sd:)
export LEAN_PATH="$D:$B/research/atg/continuation/C3129_C3136/L3133:$B/research/atg/continuation/C3121_C3128/L3125:$B/research/atg/continuation/C3113_C3120/L3117:$B/research/atg/continuation/C3105_C3112/L3109:$B/research/atg/continuation/C3097_C3104/L3101:$B/research/atg/continuation/C3089_C3096/L3093:$B/research/atg/continuation/C3081_C3088/L3085:$B/research/atg/continuation/C3073_C3080/L3077:$B/research/atg/continuation/C3065_C3072/L3069:$B/research/atg/continuation/C3057_C3064/L3061:$B/research/atg/continuation/C3049_C3056/L3053:$B/research/atg/continuation/C3041_C3048/L3045:$B/research/atg/continuation/C3033_C3040/L3037:$B/research/atg/continuation/C3025_C3032/L3029:$B/research/atg/continuation/C3017_C3024/L3021:$B/research/atg/continuation/C3009_C3016/L3013:$B/research/atg/continuation/C3001_C3008/L3005:$B/research/atg/continuation/C2993_C3000/L2997:$B/research/atg/continuation/C2985_C2992/L2989:$B/research/atg/continuation/C2977_C2984/L2981:$B/research/atg/continuation/C2969_C2976/L2973:$B/research/atg/continuation/C2961_C2968/L2965:$B/research/atg/continuation/C2953_C2960/L2957:$B/research/atg/continuation/C2945_C2952/L2949:$B/research/atg/continuation/C2937_C2944/L2941:$B/research/atg/continuation/C2929_C2936/L2933:$B/research/atg/continuation/C2921_C2928/L2925:$B/research/atg/continuation/C2913_C2920/L2917:$B/research/atg/continuation/C2905_C2912/L2909:$B/research/atg/continuation/C2897_C2904/L2901:$B/research/atg/continuation/C2889_C2896/L2893:$B/research/atg/continuation/C2881_C2888/L2885:$B/research/atg/continuation/C2873_C2880/L2877:$B/research/atg/continuation/C2865_C2872/L2869:$B/research/atg/continuation/C2857_C2864/L2861:$B/research/atg/continuation/C2849_C2856/L2853:$B/research/atg/continuation/C2841_C2848/L2845:$B/research/atg/continuation/C2833_C2840/L2837:$B/research/atg/continuation/C2825_C2832/L2829:$B/research/atg/continuation/C2817_C2824/L2821:$B/research/atg/continuation/C2809_C2816/L2813:$B/research/atg/continuation/C2801_C2808/L2805:$B/research/atg/continuation/C2793_C2800/L2797:$B/research/atg/continuation/C2785_C2792/L2789:$B/research/atg/continuation/C2777_C2784/L2781:$B/research/atg/continuation/C2769_C2776/L2773:$B/research/atg/continuation/C2761_C2768/L2765:$B/research/atg/continuation/C2753_C2760/L2757:$B/research/atg/continuation/C2745_C2752/L2749:$B/research/atg/continuation/C2737_C2744/L2741:$B/research/atg/continuation/C2729_C2736/L2733:$B/research/atg/continuation/C2721_C2728/L2725:$B/research/atg/continuation/C2713_C2720/L2717:$S:$R:$Q:$B/research/atg/continuation/C2649_C2656/L2653:$P:$U:$L:$C:$H:$MP"
for n in "$@"; do
  "$B/../toolchains/lean-4.26.0-linux/bin/lean" -j1 -o "$D/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1 || { cat "$D/$n.log"; exit 1; }
  grep -E 'error:|depends on axioms|does not depend' "$D/$n.log"
done
