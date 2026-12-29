{
  description = "lean4-name-tree — Compiler-graph symbol tree extractor & semantic, comment-preserving Lean 4 renamer";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));
    in
    {
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = with pkgs; [
            lean4
            git
            ripgrep
          ];
          shellHook = ''
            export LEAN_ABORT_ON_PANIC=1
          '';
        };
      });
    };
}
