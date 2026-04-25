{
  description = "Nix flake for par2cmdline-turbo development";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system:
          f {
            inherit system;
            pkgs = import nixpkgs { inherit system; };
          });
    in {
      packages = forAllSystems ({ pkgs, ... }: {
        default = pkgs.stdenv.mkDerivation {
          pname = "par2cmdline-turbo";
          version = "1.4.0";
          src = ./.;

          nativeBuildInputs = with pkgs; [
            autoreconfHook
          ];

          doCheck = false;
        };
      });

      devShells = forAllSystems ({ pkgs, system }: {
        default = pkgs.mkShell {
          inputsFrom = [ self.packages.${system}.default ];

          packages = with pkgs; [
            autoconf
            automake
            gnumake
            libtool
            pkg-config
          ];

          shellHook = ''
            export PATH=${pkgs.lib.makeBinPath [ pkgs.gnumake ]}:$PATH
            export MAKE=${pkgs.gnumake}/bin/make
            echo "par2cmdline-turbo dev shell"
            echo "Bootstrap/configure/build with: ./automake.sh && ./configure && $MAKE -j''${NIX_BUILD_CORES:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}"
          '';
        };
      });

      formatter = forAllSystems ({ pkgs, ... }: pkgs.nixpkgs-fmt);
    };
}
